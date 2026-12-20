#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
cool26 1.16 — Windows 桌面錄音剪輯程式
架構：非破壞性剪輯（clip 時間索引）＋硬碟串流讀取（disk streaming）
      ＋低解析度波形 peaks 快取。長達 5 小時的音檔不整檔載入記憶體。
相依：tkinter / numpy / sounddevice / miniaudio(mp3解碼) / lameenc(mp3編碼)
"""
import copy, hashlib, json, math, os, queue, struct, sys, threading, time, uuid
from dataclasses import dataclass, field, asdict

try:
    import numpy as np
except Exception:
    np = None

VERSION = "1.16"
APP_NAME = "cool26"
IS_MAC = sys.platform == "darwin"
IS_WINDOWS = sys.platform.startswith("win")
# 繁體中文字型：Windows 微軟正黑體、macOS 蘋方 TC、其他 Noto Sans CJK TC
FONT_FAMILY = ("PingFang TC" if IS_MAC else
               FONT_FAMILY if IS_WINDOWS else "Noto Sans CJK TC")
CHUNK = 8192
PEAK_BLOCK = 1024
SAMPLE_RATES = [22050, 44100, 48000, 96000]

# ---- 錄音輸入設定（Device 模組）----
# 輸入聲道模式：單支麥克風插在錄音介面單一孔時，用 Mono 只抓該孔，
# 避免另一聲道的靜音把音量稀釋；抓到的聲音會同時送到左右聲道（置中）。
INPUT_CHANNEL_MODES = [
    ("stereo", "Stereo（1+2 雙聲道）"),
    ("mono1", "Mono（僅抓取 Input 1 / 左聲道）"),
    ("mono2", "Mono（僅抓取 Input 2 / 右聲道）"),
]
INPUT_GAIN_MAX_DB = 24.0

# ---- 視窗與音軌固定高度 ----
# 音軌編輯區固定總高度 380px = 時間尺 20 + 音軌區 360
# 單軌：1 條 360px；雙軌：2 條各 175px，中間間距 10px（175+10+175=360）
EDIT_AREA_H = 380
RULER_H = 20
TRACK_GAP = 10
SINGLE_TRACK_H = 360
DOUBLE_TRACK_H = 175
SINGLE_TRACK_MIN_H = 170

def drop_decision(paths, target_track_idx, track_count, target_has_clips):
    """拖放防呆決策。回傳 (ok, message)；ok 時 message 為要載入的路徑。"""
    if not paths:
        return False, "沒有拖入檔案。"
    if len(paths) > 1:
        return False, "一次請拖曳一個音檔就好。"
    path = paths[0]
    ext = os.path.splitext(path)[1].lower()
    if ext not in (".wav", ".mp3"):
        return False, "不支援的格式：%s\n請拖曳 .wav 或 .mp3 音檔。" % (ext or "（無副檔名）")
    if target_track_idx is None:
        if track_count < 2:
            return False, "目前是單軌模式，這裡沒有第 2 軌。\n請先「檔案 → 新增音訊軌道」，或把音檔拖到第 1 軌。"
        return False, "請把音檔拖到第 1 軌或第 2 軌的區域內放開。"
    if target_has_clips:
        return False, "此軌道已有音檔，請先清空或拖曳至空白軌道。"
    return True, path

def history_push(undo_stack, redo_stack, snapshot, limit=100):
    """全新編輯動作：當前狀態推入 undo，並清空 redo。
    回傳被清空的 redo 備份，操作失敗/無變更時可還原。"""
    backup = list(redo_stack)
    undo_stack.append(snapshot)
    if len(undo_stack) > limit:
        undo_stack.pop(0)
    redo_stack.clear()
    return backup

def history_undo(undo_stack, redo_stack, current_snapshot):
    """復原：當前狀態推入 redo，取出 undo 上一步；無可復原回 None。"""
    if not undo_stack:
        return None
    redo_stack.append(current_snapshot)
    return undo_stack.pop()

def history_redo(undo_stack, redo_stack, current_snapshot):
    """重做：當前狀態推回 undo，取出 redo 剛被復原的狀態；無可重做回 None。"""
    if not redo_stack:
        return None
    undo_stack.append(current_snapshot)
    return redo_stack.pop()

def clip_selection_range(clips, anchor_clip, clicked_clip):
    """回傳 (start, end, selected_clips)：從 anchor 到 clicked 之間（含頭尾）
    所有片段的完整範圍，依時間軸順序，不只到滑鼠游標處。"""
    ordered = sorted(clips, key=lambda c: c.timeline_start)
    def _index(target):
        for i, c in enumerate(ordered):
            if c is target:
                return i
        for i, c in enumerate(ordered):
            if c.timeline_start == target.timeline_start and c.timeline_end == target.timeline_end:
                return i
        return None
    a, b = _index(anchor_clip), _index(clicked_clip)
    if a is None or b is None:
        return clicked_clip.timeline_start, clicked_clip.timeline_end, [clicked_clip]
    lo, hi = min(a, b), max(a, b)
    selected = ordered[lo:hi + 1]
    return (min(c.timeline_start for c in selected),
            max(c.timeline_end for c in selected), selected)

def default_track_heights(track_count):
    return [DOUBLE_TRACK_H, DOUBLE_TRACK_H] if track_count > 1 else [SINGLE_TRACK_H]

def process_input_block(indata, mode="mono1", gain_db=0.0):
    """把錄音輸入區塊依聲道模式與軟體增益處理成單聲道 Mono float32（n, 1）。
    mode: stereo（取左聲道）/ mono1（Input 1）/ mono2（Input 2）；
    gain_db: 0~+24 dB。只擷取單一聲道，不與另一聲道平均，輸出封頂 ±1 防爆音。"""
    block = np.asarray(indata, dtype=np.float32)
    if block.ndim == 1:
        block = block.reshape(-1, 1)
    if block.shape[1] == 0:
        block = np.zeros((len(block), 1), dtype=np.float32)
    elif mode == "mono2" and block.shape[1] >= 2:
        block = block[:, 1:2]
    else:
        block = block[:, 0:1]
    gain_db = max(0.0, min(INPUT_GAIN_MAX_DB, float(gain_db or 0.0)))
    if gain_db > 0.0:
        block = block * np.float32(10.0 ** (gain_db / 20.0))
    return np.clip(block, -1.0, 1.0).astype(np.float32)

def hostapi_name(devices, hostapis, device_index):
    try:
        return hostapis[devices[device_index]["hostapi"]]["name"]
    except Exception:
        return ""

def sort_devices_wasapi_first(options):
    """options: [(顯示名, 裝置索引, hostapi名)]，WASAPI 排最前面，其餘維持原順序。"""
    return sorted(options, key=lambda o: 0 if "wasapi" in (o[2] or "").lower() else 1)

def resolve_saved_device(devices, hostapis, saved_name, saved_hostapi, kind="input"):
    """依裝置名稱（而非索引）找回上次選的裝置，插拔介面造成索引改變也不會抓錯。
    找不到（例如介面未接上）回傳 None＝跟隨系統預設。"""
    if not saved_name:
        return None
    key = "max_input_channels" if kind == "input" else "max_output_channels"
    matches = [i for i, d in enumerate(devices)
               if d.get("name") == saved_name and d.get(key, 0) > 0]
    if not matches:
        return None
    for i in matches:  # 優先同 hostapi，其次 WASAPI
        if hostapi_name(devices, hostapis, i) == saved_hostapi:
            return i
    for i in matches:
        if "wasapi" in hostapi_name(devices, hostapis, i).lower():
            return i
    return matches[0]

def fmt_hms(seconds):
    seconds = max(0, int(round(seconds)))
    return "%02d:%02d:%02d" % (seconds // 3600, (seconds // 60) % 60, seconds % 60)

def parse_hms(text):
    text = (text or "").strip()
    parts = text.split(":")
    try:
        nums = [float(p) for p in parts]
    except ValueError:
        return None
    if len(nums) == 3:
        return nums[0] * 3600 + nums[1] * 60 + nums[2]
    if len(nums) == 2:
        return nums[0] * 60 + nums[1]
    if len(nums) == 1:
        return nums[0]
    return None

class WavSource:
    """以 seek 分塊讀取 wav，不整檔載入。支援 PCM 16/24/32 與 32-bit float。"""
    def __init__(self, path):
        self.path = path
        self.sample_rate = 44100
        self.channels = 2
        self.bits = 16
        self.audio_format = 1
        self.data_offset = 44
        self.frames = 0
        self._parse()

    def _parse(self):
        with open(self.path, "rb") as f:
            riff = f.read(12)
            if len(riff) < 12 or riff[0:4] not in (b"RIFF", b"RF64") or riff[8:12] != b"WAVE":
                raise ValueError("不是有效的 WAV 檔：" + self.path)
            while True:
                head = f.read(8)
                if len(head) < 8:
                    break
                cid, size = head[0:4], struct.unpack("<I", head[4:8])[0]
                if cid == b"fmt ":
                    data = f.read(size)
                    if len(data) < 16:
                        raise ValueError("WAV 檔頭不完整（fmt 區塊太短）：%s" % self.path)
                    self.audio_format, self.channels, self.sample_rate = struct.unpack("<HHI", data[0:8])
                    self.bits = struct.unpack("<H", data[14:16])[0]
                    if not (1 <= self.channels <= 8 and 8000 <= self.sample_rate <= 384000
                            and self.bits in (8, 16, 24, 32, 64)):
                        raise ValueError(
                            "WAV 檔頭異常（聲道 %d、取樣率 %d、位元 %d）：%s"
                            % (self.channels, self.sample_rate, self.bits, self.path))
                    if self.audio_format == 0xFFFE and len(data) >= 40:
                        self.audio_format = struct.unpack("<H", data[24:26])[0]
                    if size % 2:
                        f.seek(1, 1)
                elif cid == b"data":
                    self.data_offset = f.tell()
                    bytes_per_frame = max(1, self.channels * (self.bits // 8))
                    file_size = os.fstat(f.fileno()).st_size
                    data_bytes = min(size, file_size - self.data_offset) if size != 0xFFFFFFFF else file_size - self.data_offset
                    self.frames = max(0, data_bytes) // bytes_per_frame
                    break
                else:
                    f.seek(size + (size % 2), 1)

    @property
    def bytes_per_sample(self):
        return self.bits // 8

    def read_frames(self, start, count):
        out = np.zeros((count, 2), dtype=np.float32)
        if count <= 0 or start >= self.frames:
            return out
        start = max(0, start)
        count = min(count, self.frames - start)
        if count <= 0:
            return out
        bps = self.bytes_per_sample
        with open(self.path, "rb") as f:
            f.seek(self.data_offset + start * self.channels * bps)
            raw = f.read(count * self.channels * bps)
        n = len(raw) // (self.channels * bps)
        if n <= 0:
            return out
        raw = raw[: n * self.channels * bps]
        if self.audio_format == 3:
            if self.bits == 32:
                a = np.frombuffer(raw, dtype="<f4").astype(np.float32)
            else:
                a = np.frombuffer(raw, dtype="<f8").astype(np.float32)
        elif self.bits == 16:
            a = np.frombuffer(raw, dtype="<i2").astype(np.float32) / 32768.0
        elif self.bits == 24:
            b = np.frombuffer(raw, dtype=np.uint8).reshape(-1, 3).astype(np.int32)
            v = b[:, 0] | (b[:, 1] << 8) | (b[:, 2] << 16)
            v = np.where(v >= 0x800000, v - 0x1000000, v)
            a = v.astype(np.float32) / 8388608.0
        elif self.bits == 32:
            a = np.frombuffer(raw, dtype="<i4").astype(np.float32) / 2147483648.0
        elif self.bits == 8:
            a = (np.frombuffer(raw, dtype=np.uint8).astype(np.float32) - 128.0) / 128.0
        else:
            raise ValueError("不支援的 WAV 位元深度：%d" % self.bits)
        a = a.reshape(n, self.channels)
        if self.channels == 1:
            out[:n, 0] = a[:, 0]
            out[:n, 1] = a[:, 0]
        else:
            out[:n, :] = a[:, :2]
        return out

class WavWriter:
    """串流寫入 wav（16/24-bit PCM 或 32-bit float），結束時回填 header。"""
    def __init__(self, path, sample_rate, channels=2, bits=16, float_fmt=False):
        self.path, self.sample_rate, self.channels = path, sample_rate, channels
        self.bits = 32 if float_fmt else bits
        self.float_fmt = float_fmt
        self.frames = 0
        self.f = open(path, "wb")
        # 建立當下就寫入有效檔頭（data 長度先 0，close 時回填正確長度）。
        # 錄音流程建立 writer 後會立刻把檔案登記為來源並解析檔頭，
        # 若檔頭是空白 0，解析會判定「不是有效的 WAV 檔」而錄音無法開始。
        self.f.write(self._header(0))
        self.f.flush()  # 立刻落盤，緊接著的檔頭解析才讀得到

    def _header(self, data_bytes):
        bps = self.bits // 8
        fmt = 3 if self.float_fmt else 1
        # 長音檔（5 小時 float 立體聲約 6.3GB）超過 RIFF 32-bit 大小欄位上限，
        # 直接 pack 會溢位報錯。封頂為 0xFFFFFFFF（串流慣例），
        # 讀取時以實際檔案大小計算 frames。
        capped = min(max(0, int(data_bytes)), 0xFFFFFFFF)
        riff_size = min(36 + capped, 0xFFFFFFFF)
        header = b"RIFF" + struct.pack("<I", riff_size) + b"WAVEfmt " + struct.pack(
            "<IHHIIHH", 16, fmt, self.channels, self.sample_rate,
            self.sample_rate * self.channels * bps, self.channels * bps, self.bits)
        header += b"data" + struct.pack("<I", capped)
        return header

    def write(self, block):
        if block is None or len(block) == 0:
            return
        a = np.asarray(block, dtype=np.float32)
        if a.ndim == 1:
            a = a.reshape(-1, 1)
        if a.shape[1] < self.channels:
            a = np.repeat(a, self.channels, axis=1)[:, : self.channels]
        a = np.clip(a[:, : self.channels], -1.0, 1.0)
        if self.float_fmt:
            data = a.astype("<f4").tobytes()
        elif self.bits == 16:
            data = np.round(a * 32767.0).astype("<i2").tobytes()
        elif self.bits == 24:
            v = np.round(a * 8388607.0).astype(np.int32).ravel()
            b = np.empty((len(v), 3), dtype=np.uint8)
            b[:, 0] = v & 0xFF
            b[:, 1] = (v >> 8) & 0xFF
            b[:, 2] = (v >> 16) & 0xFF
            data = b.tobytes()
        elif self.bits == 32:
            data = np.round(a * 2147483647.0).astype("<i4").tobytes()
        else:
            raise ValueError("bits")
        self.f.write(data)
        self.frames += len(a)

    def close(self):
        data_bytes = self.frames * self.channels * (self.bits // 8)
        self.f.seek(0)
        self.f.write(self._header(data_bytes))
        self.f.close()

    def __enter__(self):
        return self

    def __exit__(self, *a):
        self.close()

@dataclass
class Source:
    id: str
    path: str
    sample_rate: int
    frames: int
    name: str = ""
    channels: int = 2
    _wav: object = field(default=None, repr=False, compare=False)

    def wav(self):
        if self._wav is None:
            self._wav = WavSource(self.path)
        return self._wav

    def read(self, start, count):
        return self.wav().read_frames(start, count)


# Microsoft ADPCM（4-bit 壓縮，WAV 格式代號 2）
ADPCM_COEFF1 = np.array([256, 512, 0, 192, 240, 460, 392], dtype=np.int32)
ADPCM_COEFF2 = np.array([0, -256, 0, 64, 0, -208, -232], dtype=np.int32)
ADPCM_ADAPT = np.array([230, 230, 230, 230, 307, 409, 512, 614,
                        768, 614, 512, 409, 307, 230, 230, 230], dtype=np.int32)
ADPCM_SAMPLES_PER_BLOCK = 500  # 立體聲 block 512 bytes、單聲道 256 bytes，每區塊皆 500 樣本

def _adpcm_encode_blocks(samples):
    """samples: (nblocks, 500, channels) int16 → Microsoft ADPCM 資料 bytes。
    以區塊為單位向量化（7 種預測器全試、挑誤差最小者），長音檔也快。"""
    x = samples.astype(np.int32)
    nb, _, channels = x.shape
    s1 = np.repeat(x[:, 1, :][:, :, None], 7, axis=2)
    s2 = np.repeat(x[:, 0, :][:, :, None], 7, axis=2)
    delta = np.full((nb, channels, 7), 16, dtype=np.int32)
    err = np.zeros((nb, channels, 7), dtype=np.int64)
    nibbles = np.zeros((nb, ADPCM_SAMPLES_PER_BLOCK - 2, channels, 7), dtype=np.uint8)
    for i in range(2, ADPCM_SAMPLES_PER_BLOCK):
        pred = (s1 * ADPCM_COEFF1 + s2 * ADPCM_COEFF2) // 256
        diff = x[:, i, :][:, :, None] - pred
        mag = np.minimum(7, (np.abs(diff) + delta // 2) // np.maximum(delta, 1))
        nib = np.where(diff < 0, (16 - mag) % 16, mag).astype(np.uint8)
        nibbles[:, i - 2] = nib
        recon = np.clip(pred + np.sign(diff) * (mag * delta), -32768, 32767)
        err += (x[:, i, :][:, :, None] - recon).astype(np.int64) ** 2
        delta = np.maximum(16, delta * ADPCM_ADAPT[nib] // 256)
        s2 = s1
        s1 = recon
    best = np.argmin(err, axis=2)
    out = bytearray()
    idx = np.arange(ADPCM_SAMPLES_PER_BLOCK - 2)
    for b in range(nb):
        out += bytes(int(best[b, ch]) for ch in range(channels))
        out += struct.pack("<%dh" % channels, *([16] * channels))
        out += struct.pack("<%dh" % channels,
                           *[int(x[b, 1, ch]) for ch in range(channels)])
        out += struct.pack("<%dh" % channels,
                           *[int(x[b, 0, ch]) for ch in range(channels)])
        if channels == 2:
            left = nibbles[b, idx, 0, best[b, 0]]
            right = nibbles[b, idx, 1, best[b, 1]]
            out += ((left.astype(np.uint8) << 4) | right.astype(np.uint8)).tobytes()
        else:
            mono = nibbles[b, idx, 0, best[b, 0]].astype(np.uint8)
            out += ((mono[0::2] << 4) | mono[1::2]).tobytes()
    return bytes(out)

class AdpcmWriter:
    """串流寫入 Microsoft ADPCM wav（單聲道或立體聲，4-bit 壓縮）。"""
    def __init__(self, path, sample_rate, channels=2):
        self.path, self.sample_rate = path, sample_rate
        self.channels = channels
        self.block_align = 512 if channels == 2 else 256
        self.frames = 0
        self._buf = np.zeros((0, channels), dtype=np.int16)
        self._data_bytes = 0
        self.f = open(path, "wb")
        self.f.write(self._header(0, 0))
        self.f.flush()

    def _header(self, data_bytes, total_frames):
        fmt = struct.pack("<HHIIHHH", 2, self.channels, self.sample_rate,
                          self.sample_rate * self.block_align // ADPCM_SAMPLES_PER_BLOCK,
                          self.block_align, 4, 32)
        fmt += struct.pack("<HH", ADPCM_SAMPLES_PER_BLOCK, 7)
        for a, b in zip(ADPCM_COEFF1, ADPCM_COEFF2):
            fmt += struct.pack("<hh", int(a), int(b))
        riff_size = 4 + (8 + len(fmt)) + (8 + 4) + (8 + data_bytes)
        return (b"RIFF" + struct.pack("<I", min(riff_size, 0xFFFFFFFF)) + b"WAVE"
                + b"fmt " + struct.pack("<I", len(fmt)) + fmt
                + b"fact" + struct.pack("<I", 4) + struct.pack("<I", total_frames)
                + b"data" + struct.pack("<I", min(data_bytes, 0xFFFFFFFF)))

    def write(self, block):
        if block is None or len(block) == 0:
            return
        a = np.asarray(block, dtype=np.float32)
        if a.ndim == 1:
            a = a.reshape(-1, 1)
        if a.shape[1] < self.channels:
            a = np.repeat(a, self.channels, axis=1)
        pcm = np.round(np.clip(a[:, :self.channels], -1.0, 1.0) * 32767.0).astype(np.int16)
        self.frames += len(pcm)
        self._buf = np.concatenate([self._buf, pcm]) if len(self._buf) else pcm
        nblocks = len(self._buf) // ADPCM_SAMPLES_PER_BLOCK
        if nblocks >= 256:
            chunk = self._buf[:nblocks * ADPCM_SAMPLES_PER_BLOCK]
            self._buf = self._buf[nblocks * ADPCM_SAMPLES_PER_BLOCK:]
            data = _adpcm_encode_blocks(
                chunk.reshape(nblocks, ADPCM_SAMPLES_PER_BLOCK, self.channels))
            self.f.write(data)
            self._data_bytes += len(data)

    def close(self):
        if len(self._buf):
            pad = ADPCM_SAMPLES_PER_BLOCK - (len(self._buf) % ADPCM_SAMPLES_PER_BLOCK)
            if pad == ADPCM_SAMPLES_PER_BLOCK:
                pad = 0
            buf = np.pad(self._buf, ((0, pad), (0, 0))) if pad else self._buf
            data = _adpcm_encode_blocks(
                buf.reshape(-1, ADPCM_SAMPLES_PER_BLOCK, self.channels))
            self.f.write(data)
            self._data_bytes += len(data)
            self._buf = np.zeros((0, self.channels), dtype=np.int16)
        self.f.seek(0)
        self.f.write(self._header(self._data_bytes, self.frames))
        self.f.close()

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        self.close()

@dataclass
class Clip:
    source_id: str
    src_start: int
    src_end: int
    timeline_start: int
    gain: float = 1.0
    name: str = ""

    @property
    def length(self):
        return max(0, self.src_end - self.src_start)

    @property
    def timeline_end(self):
        return self.timeline_start + self.length

@dataclass
class Track:
    name: str
    clips: list = field(default_factory=list)
    height: int = SINGLE_TRACK_H

    def sort(self):
        self.clips.sort(key=lambda c: c.timeline_start)

    @property
    def end(self):
        return max([c.timeline_end for c in self.clips], default=0)

class Project:
    def __init__(self, sample_rate=44100, track_count=1):
        self.sample_rate = sample_rate
        _heights = default_track_heights(track_count)
        self.tracks = [Track("第 1 軌（主錄音）", height=_heights[0])] + \
            ([Track("第 2 軌（配樂）", height=_heights[1])] if track_count > 1 else [])
        self.sources = {}
        self.bookmarks = []
        self.filename = "未命名"
        self.selection = None
        self.playhead = 0
        self.active_track = 0

    @property
    def duration_frames(self):
        return max([t.end for t in self.tracks], default=0)

    def add_source(self, path, sample_rate=None, frames=None, name="", channels=None):
        w = WavSource(path)
        sid = uuid.uuid4().hex[:12]
        src = Source(sid, path, sample_rate or w.sample_rate,
                     frames if frames is not None else w.frames,
                     name or os.path.basename(path),
                     channels if channels in (1, 2) else min(2, max(1, w.channels)),
                     _wav=w)
        self.sources[sid] = src
        return src

    def snapshot(self):
        return {
            "sample_rate": self.sample_rate, "filename": self.filename,
            "tracks": copy.deepcopy(self.tracks),
            "sources": {k: Source(v.id, v.path, v.sample_rate, v.frames, v.name, getattr(v, 'channels', 2))
                        for k, v in self.sources.items()},
            "bookmarks": list(self.bookmarks), "selection": self.selection,
            "playhead": self.playhead, "active_track": self.active_track,
        }

    def restore(self, snap):
        self.sample_rate = snap["sample_rate"]
        self.filename = snap["filename"]
        self.tracks = copy.deepcopy(snap["tracks"])
        self.sources = {k: Source(v.id, v.path, v.sample_rate, v.frames, v.name, getattr(v, 'channels', 2))
                        for k, v in snap["sources"].items()}
        self.bookmarks = list(snap["bookmarks"])
        self.selection = snap["selection"]
        self.playhead = snap["playhead"]
        self.active_track = snap["active_track"]

    def to_json(self):
        return {
            "version": VERSION, "sample_rate": self.sample_rate, "filename": self.filename,
            "sources": [asdict(Source(v.id, v.path, v.sample_rate, v.frames, v.name, getattr(v, 'channels', 2)))
                        for v in self.sources.values()],
            "tracks": [{"name": t.name, "height": t.height,
                        "clips": [asdict(c) for c in t.clips]} for t in self.tracks],
            "bookmarks": self.bookmarks, "selection": self.selection,
            "playhead": self.playhead, "active_track": self.active_track,
        }

    @classmethod
    def from_json(cls, d):
        p = cls(d.get("sample_rate", 44100), 1)
        p.filename = d.get("filename", "未命名")
        p.sources = {}
        for s in d.get("sources", []):
            if os.path.exists(s["path"]):
                p.sources[s["id"]] = Source(s["id"], s["path"], s["sample_rate"], s["frames"], s.get("name", ""), s.get("channels", 2))
        p.tracks = []
        for t in d.get("tracks", []):
            tr = Track(t["name"], [Clip(**c) for c in t["clips"] if c["source_id"] in p.sources],
                       t.get("height", SINGLE_TRACK_H))
            p.tracks.append(tr)
        if not p.tracks:
            p.tracks = [Track("第 1 軌（主錄音）")]
        for _tr, _h in zip(p.tracks, default_track_heights(len(p.tracks))):
            _tr.height = _h
        p.bookmarks = d.get("bookmarks", [])
        sel = d.get("selection")
        p.selection = tuple(sel) if sel else None
        p.playhead = d.get("playhead", 0)
        p.active_track = d.get("active_track", 0)
        return p

    def read_track_range(self, track_idx, start, count):
        out = np.zeros((count, 2), dtype=np.float32)
        if track_idx < 0 or track_idx >= len(self.tracks):
            return out
        end = start + count
        for clip in self.tracks[track_idx].clips:
            if clip.timeline_end <= start or clip.timeline_start >= end:
                continue
            src = self.sources.get(clip.source_id)
            if src is None:
                continue
            ov_start = max(start, clip.timeline_start)
            ov_end = min(end, clip.timeline_end)
            src_pos = clip.src_start + (ov_start - clip.timeline_start)
            block = src.read(src_pos, ov_end - ov_start)
            out[ov_start - start: ov_end - start] += block * np.float32(clip.gain)
        return out

    def read_mix_range(self, start, count):
        out = np.zeros((count, 2), dtype=np.float32)
        for i in range(len(self.tracks)):
            out += self.read_track_range(i, start, count)
        return out

    def iter_track_range(self, track_idx, start, end, chunk=CHUNK):
        pos = start
        while pos < end:
            n = min(chunk, end - pos)
            yield self.read_track_range(track_idx, pos, n)
            pos += n

    def peak_in_range(self, track_idx, start, end):
        peak = 0.0
        for block in self.iter_track_range(track_idx, start, end):
            if len(block):
                peak = max(peak, float(np.max(np.abs(block))))
        return peak

def split_at(project, track_idx, pos):
    track = project.tracks[track_idx]
    changed = False
    new_clips = []
    for c in track.clips:
        if c.timeline_start < pos < c.timeline_end:
            off = pos - c.timeline_start
            new_clips.append(Clip(c.source_id, c.src_start, c.src_start + off, c.timeline_start, c.gain, c.name))
            new_clips.append(Clip(c.source_id, c.src_start + off, c.src_end, pos, c.gain, c.name))
            changed = True
        else:
            new_clips.append(c)
    track.clips = new_clips
    track.sort()
    return changed

def delete_range(project, track_idx, start, end, ripple=False):
    split_at(project, track_idx, start)
    split_at(project, track_idx, end)
    track = project.tracks[track_idx]
    track.clips = [c for c in track.clips if not (c.timeline_start >= start and c.timeline_end <= end)]
    if ripple:
        delta = end - start
        for c in track.clips:
            if c.timeline_start >= end:
                c.timeline_start -= delta
    track.sort()

def copy_range(project, track_idx, start, end):
    result = []
    for c in project.tracks[track_idx].clips:
        if c.timeline_end <= start or c.timeline_start >= end:
            continue
        ov_s, ov_e = max(start, c.timeline_start), min(end, c.timeline_end)
        result.append(Clip(c.source_id,
                           c.src_start + (ov_s - c.timeline_start),
                           c.src_start + (ov_e - c.timeline_start),
                           ov_s - start, c.gain, c.name))
    return result

def paste_clips(project, track_idx, pos, clips):
    if not clips:
        return 0
    total = max(c.timeline_end for c in clips)
    split_at(project, track_idx, pos)
    track = project.tracks[track_idx]
    for c in track.clips:
        if c.timeline_start >= pos:
            c.timeline_start += total
    for c in clips:
        track.clips.append(Clip(c.source_id, c.src_start, c.src_end,
                                pos + c.timeline_start, c.gain, c.name))
    track.sort()
    return total

def merge_adjacent(project, track_idx, pos=None, sel=None):
    track = project.tracks[track_idx]
    track.sort()
    pairs = [(track.clips[i], track.clips[i + 1]) for i in range(len(track.clips) - 1)
             if track.clips[i].timeline_end == track.clips[i + 1].timeline_start]
    if not pairs:
        return None
    chosen = None
    if sel:
        for a, b in pairs:
            if a.timeline_start >= sel[0] - 1 and b.timeline_end <= sel[1] + 1:
                chosen = (a, b)
                break
    if chosen is None and pos is not None:
        for a, b in pairs:
            if a.timeline_start <= pos <= b.timeline_end:
                chosen = (a, b)
                break
    if chosen is None:
        chosen = pairs[0]
    a, b = chosen
    if a.source_id == b.source_id and a.src_end == b.src_start and a.gain == b.gain:
        track.clips.remove(b)
        a.src_end = b.src_end
        track.sort()
        return ("index", a.timeline_start, a.timeline_end)
    return ("render", a.timeline_start, b.timeline_end)

def replace_range_with_source(project, track_idx, start, end, new_source, new_length):
    split_at(project, track_idx, start)
    split_at(project, track_idx, end)
    track = project.tracks[track_idx]
    track.clips = [c for c in track.clips if not (c.timeline_start >= start and c.timeline_end <= end)]
    delta = new_length - (end - start)
    if delta != 0:
        for c in track.clips:
            if c.timeline_start >= end:
                c.timeline_start += delta
    if new_length > 0:
        track.clips.append(Clip(new_source.id, 0, new_length, start, 1.0, new_source.name))
    track.sort()
    return delta

def read_clips_range(sources, clips, start, count):
    """讀取剪貼簿片段清單在 [start, start+count) 的混音樣本（float32 立體聲）。"""
    out = np.zeros((count, 2), dtype=np.float32)
    if count <= 0:
        return out
    for c in clips:
        ov_s = max(start, c.timeline_start)
        ov_e = min(start + count, c.timeline_end)
        if ov_e <= ov_s:
            continue
        src = sources.get(c.source_id)
        if src is None:
            continue
        wav = WavSource(src.path)
        block = wav.read_frames(c.src_start + (ov_s - c.timeline_start), ov_e - ov_s)
        out[ov_s - start: ov_s - start + len(block)] += block * np.float32(c.gain)
    return out

class MixPasteProcessor:
    """混音貼上：原軌樣本 + 剪貼簿樣本疊加。"""
    def __init__(self, sources, clips):
        self.sources, self.clips, self.pos = sources, clips, 0
    def process(self, block):
        add = read_clips_range(self.sources, self.clips, self.pos, len(block))
        self.pos += len(block)
        return (block + add).astype(np.float32)
    def flush(self):
        return np.zeros((0, 2), dtype=np.float32)

def shared_clipboard_dir():
    d = os.path.join(os.path.expanduser("~/.cool26"), "clipboard")
    os.makedirs(d, exist_ok=True)
    return d

def write_shared_clipboard(project, track_idx, start, end):
    """把選取範圍渲染成共用剪貼簿 WAV + 索引，供其他 cool26 視窗貼上。"""
    d = shared_clipboard_dir()
    path = os.path.join(d, "clip-%s.wav" % uuid.uuid4().hex[:10])
    frames = 0
    with WavWriter(path, project.sample_rate, 2, float_fmt=True) as w:
        for block in project.iter_track_range(track_idx, start, end):
            w.write(block)
            frames += len(block)
    meta = {"path": path, "frames": frames, "sample_rate": project.sample_rate,
            "name": "剪貼簿", "created": time.time()}
    tmp = os.path.join(d, "clipboard.json.tmp")
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(meta, f, ensure_ascii=False)
    os.replace(tmp, os.path.join(d, "clipboard.json"))
    return meta

def read_shared_clipboard():
    p = os.path.join(os.path.expanduser("~/.cool26"), "clipboard", "clipboard.json")
    try:
        with open(p, "r", encoding="utf-8") as f:
            meta = json.load(f)
        if meta.get("path") and os.path.exists(meta["path"]) and meta.get("frames", 0) > 0:
            meta["mtime"] = os.path.getmtime(p)
            return meta
    except Exception:
        pass
    return None

def peaks_cache_path(temp_dir, source_path):
    try:
        st = os.stat(source_path)
        key = "%s|%d|%d" % (os.path.abspath(source_path), st.st_size, int(st.st_mtime))
    except OSError:
        key = source_path
    h = hashlib.sha1(key.encode("utf-8", "ignore")).hexdigest()[:20]
    d = os.path.join(temp_dir, "peaks")
    os.makedirs(d, exist_ok=True)
    return os.path.join(d, h + ".npy")

def build_peaks(source_path, temp_dir, progress=None):
    cache = peaks_cache_path(temp_dir, source_path)
    wav = WavSource(source_path)
    n_blocks = (wav.frames + PEAK_BLOCK - 1) // PEAK_BLOCK
    if os.path.exists(cache):
        try:
            arr = np.load(cache, mmap_mode="r")
            if arr.shape[0] == n_blocks:
                return arr
        except Exception:
            pass
    peaks = np.zeros((n_blocks, 2, 2), dtype=np.float32)
    pos = 0
    while pos < wav.frames:
        n = min(PEAK_BLOCK * 64, wav.frames - pos)
        block = wav.read_frames(pos, n)
        usable = (len(block) // PEAK_BLOCK) * PEAK_BLOCK
        if usable:
            reshaped = block[:usable].reshape(-1, PEAK_BLOCK, 2)
            idx = pos // PEAK_BLOCK
            peaks[idx: idx + reshaped.shape[0], 0, :] = reshaped.min(axis=1)
            peaks[idx: idx + reshaped.shape[0], 1, :] = reshaped.max(axis=1)
        if len(block) > usable:
            tail = block[usable:]
            idx = (pos + usable) // PEAK_BLOCK
            if idx < n_blocks:
                peaks[idx, 0, :] = tail.min(axis=0)
                peaks[idx, 1, :] = tail.max(axis=0)
        pos += n
        if progress:
            progress(pos / max(1, wav.frames))
    tmp = cache + ".tmp.npy"
    np.save(tmp, peaks)
    os.replace(tmp, cache)
    return np.load(cache, mmap_mode="r")

class GainProcessor:
    def __init__(self, factor):
        self.factor = factor
    def process(self, block):
        return (block * np.float32(self.factor)).astype(np.float32)
    def flush(self):
        return np.zeros((0, 2), dtype=np.float32)

class FadeProcessor:
    def __init__(self, total_frames, fade_in=True, proportion=1.0):
        self.total = max(1, total_frames)
        self.fade_in = fade_in
        self.fade_len = max(1, int(self.total * max(0.01, min(1.0, proportion))))
        self.pos = 0
    def process(self, block):
        n = len(block)
        idx = np.arange(self.pos, self.pos + n, dtype=np.float32)
        if self.fade_in:
            g = np.clip(idx / self.fade_len, 0.0, 1.0)
        else:
            start = self.total - self.fade_len
            g = np.clip(1.0 - (idx - start) / self.fade_len, 0.0, 1.0)
        self.pos += n
        return (block * g[:, None]).astype(np.float32)
    def flush(self):
        return np.zeros((0, 2), dtype=np.float32)

class EchoProcessor:
    """Ratio=回授衰減比例, Delay=毫秒, Initial Echo Volume=第一次回音音量。"""
    def __init__(self, sample_rate, ratio=0.5, delay_ms=250.0, initial_volume=0.5):
        self.delay = max(1, int(sample_rate * delay_ms / 1000.0))
        self.ratio = float(ratio)
        self.initial = float(initial_volume)
        self.buffer = np.zeros((self.delay, 2), dtype=np.float32)
        self.pos = 0
    def process(self, block):
        # 以 delay 為區塊向量化，避免逐 sample Python 迴圈拖慢長檔
        out = np.empty_like(block)
        i = 0
        n = len(block)
        while i < n:
            take = min(n - i, self.delay - self.pos)
            delayed = self.buffer[self.pos:self.pos + take]
            seg = block[i:i + take]
            out[i:i + take] = seg + delayed * self.initial
            self.buffer[self.pos:self.pos + take] = seg + delayed * self.ratio
            self.pos = (self.pos + take) % self.delay
            i += take
        return out
    def flush(self):
        return np.zeros((0, 2), dtype=np.float32)

class SpectralGateProcessor:
    """頻譜閘門降噪：以噪音樣本的平均頻譜為特徵，逐頻帶壓低噪音。"""
    def __init__(self, noise_profile, reduction_db=12.0, sensitivity=1.0, freq_smooth=3):
        self.profile = noise_profile
        self.floor = 10.0 ** (-abs(reduction_db) / 20.0)
        self.sensitivity = float(sensitivity)
        self.freq_smooth = max(1, int(freq_smooth))
        self.win = 2048
        self.hop = 512
        self.window = np.hanning(self.win).astype(np.float32)
        self.in_buf = np.zeros((0, 2), dtype=np.float32)
        self.out_buf = np.zeros((self.win, 2), dtype=np.float32)
        self.norm_buf = np.zeros((self.win, 1), dtype=np.float32)

    def _smooth(self, x):
        k = self.freq_smooth
        if k <= 1:
            return x
        kernel = np.ones(k, dtype=np.float32) / k
        return np.stack([np.convolve(x[:, c], kernel, mode="same") for c in range(x.shape[1])], axis=1)

    def _frame(self, frame):
        spec = np.fft.rfft(frame * self.window[:, None], axis=0)
        mag = np.abs(spec)
        noise = self._smooth(self.profile) * self.sensitivity
        gain = np.maximum(1.0 - noise / (mag + 1e-9), self.floor)
        gain = self._smooth(gain.astype(np.float32))
        out = np.fft.irfft(spec * gain, n=self.win, axis=0).astype(np.float32)
        return out * self.window[:, None]

    def process(self, block):
        self.in_buf = np.vstack([self.in_buf, block]) if len(self.in_buf) else block.copy()
        outputs = []
        while len(self.in_buf) >= self.win:
            frame = self.in_buf[: self.win]
            self.in_buf = self.in_buf[self.hop:]
            processed = self._frame(frame)
            self.out_buf += processed
            self.norm_buf += (self.window ** 2)[:, None]
            emit = self.out_buf[: self.hop] / np.maximum(self.norm_buf[: self.hop], 1e-9)
            outputs.append(emit.astype(np.float32))
            self.out_buf = np.vstack([self.out_buf[self.hop:], np.zeros((self.hop, 2), dtype=np.float32)])
            self.norm_buf = np.vstack([self.norm_buf[self.hop:], np.zeros((self.hop, 1), dtype=np.float32)])
        if outputs:
            return np.vstack(outputs)
        return np.zeros((0, 2), dtype=np.float32)

    def flush(self):
        pad = np.zeros((self.win, 2), dtype=np.float32)
        return self.process(pad)

def noise_profile_from_blocks(blocks):
    win, hop = 2048, 512
    window = np.hanning(win).astype(np.float32)
    buf = np.zeros((0, 2), dtype=np.float32)
    total = None
    count = 0
    for block in blocks:
        buf = np.vstack([buf, block]) if len(buf) else block.copy()
        while len(buf) >= win:
            spec = np.abs(np.fft.rfft(buf[:win] * window[:, None], axis=0))
            total = spec if total is None else total + spec
            count += 1
            buf = buf[hop:]
    if total is None or count == 0:
        return np.zeros((win // 2 + 1, 2), dtype=np.float32)
    return (total / count).astype(np.float32)

def wsola_render(read_fn, total_frames, rate, writer, sample_rate=44100):
    """WSOLA 變速不變調。rate>1 變快（變短），rate<1 變慢（變長）。
    read_fn(start,count) 隨機存取串流讀取，不整段載入。"""
    win = 1024
    hop_s = 256
    window = np.hanning(win).astype(np.float32)
    if total_frames <= win:
        block = read_fn(0, total_frames)
        target = max(1, int(round(total_frames / rate)))
        idx = np.linspace(0, total_frames - 1, target).astype(np.int64)
        writer.write(block[idx])
        return target
    out_len = int(round(total_frames / rate))
    tolerance = win // 2
    ola = np.zeros((win, 2), dtype=np.float32)
    norm = np.zeros((win, 1), dtype=np.float32)
    written = 0
    analysis_pos = 0.0
    prev_frame = None
    pending = []
    pending_len = 0

    def emit(block):
        nonlocal written, pending_len
        pending.append(block)
        pending_len += len(block)
        if pending_len >= CHUNK:
            data = np.vstack(pending)
            pending.clear()
            pending_len = 0
            writer.write(data)
            written += len(data)

    while written + pending_len < out_len:
        center = int(round(analysis_pos))
        if prev_frame is None:
            start = max(0, min(center, total_frames - win))
            frame = read_fn(start, win)
        else:
            search_start = max(0, center - tolerance)
            search_end = min(total_frames - win, center + tolerance)
            if search_end <= search_start:
                start = max(0, min(center, total_frames - win))
                frame = read_fn(start, win)
            else:
                overlap = win - hop_s
                ref = prev_frame[hop_s: hop_s + overlap]
                best, best_score = search_start, -1e18
                step = 64
                candidates = list(range(search_start, search_end + 1, step))
                if candidates[-1] != search_end:
                    candidates.append(search_end)
                for cand in candidates:
                    seg = read_fn(cand, overlap)
                    score = float(np.sum(seg * ref))
                    if score > best_score:
                        best_score, best = score, cand
                for cand in range(max(search_start, best - step), min(search_end, best + step) + 1, 8):
                    seg = read_fn(cand, overlap)
                    score = float(np.sum(seg * ref))
                    if score > best_score:
                        best_score, best = score, cand
                frame = read_fn(best, win)
        prev_frame = frame
        ola += frame * window[:, None]
        norm += (window ** 2)[:, None]
        emit((ola[:hop_s] / np.maximum(norm[:hop_s], 1e-9)).astype(np.float32))
        ola = np.vstack([ola[hop_s:], np.zeros((hop_s, 2), dtype=np.float32)])
        norm = np.vstack([norm[hop_s:], np.zeros((hop_s, 1), dtype=np.float32)])
        analysis_pos += hop_s * rate
        if analysis_pos > total_frames + win:
            break
    if pending:
        data = np.vstack(pending)
        writer.write(data)
        written += len(data)
    return written

def render_effect(project, track_idx, start, end, processor, temp_dir, name="effect"):
    os.makedirs(temp_dir, exist_ok=True)
    path = os.path.join(temp_dir, "%s-%s.wav" % (name, uuid.uuid4().hex[:10]))
    frames = 0
    with WavWriter(path, project.sample_rate, 2, float_fmt=True) as w:
        for block in project.iter_track_range(track_idx, start, end):
            out = processor.process(block)
            if len(out):
                w.write(np.clip(out, -1.0, 1.0))
                frames += len(out)
        tail = processor.flush()
        if len(tail):
            keep = max(0, (end - start) - frames)
            if keep:
                w.write(np.clip(tail[:keep], -1.0, 1.0))
                frames += keep
        if frames < end - start:
            w.write(np.zeros((end - start - frames, 2), dtype=np.float32))
            frames = end - start
    src = project.add_source(path, project.sample_rate, frames, name)
    return src, frames

def render_speed(project, track_idx, start, end, rate, temp_dir):
    os.makedirs(temp_dir, exist_ok=True)
    path = os.path.join(temp_dir, "speed-%s.wav" % uuid.uuid4().hex[:10])

    def read_fn(s, n):
        return project.read_track_range(track_idx, start + s, n)

    with WavWriter(path, project.sample_rate, 2, float_fmt=True) as w:
        frames = wsola_render(read_fn, end - start, rate, w, project.sample_rate)
    src = project.add_source(path, project.sample_rate, frames, "變速")
    return src, frames

def convert_wav_streaming(src_path, dst_path, target_sr, progress=None):
    wav = WavSource(src_path)
    out_ch = min(2, max(1, wav.channels))
    ratio = target_sr / wav.sample_rate
    total_out = int(round(wav.frames * ratio))
    written = 0
    with WavWriter(dst_path, target_sr, out_ch, float_fmt=True) as w:
        while written < total_out:
            n_out = min(CHUNK, total_out - written)
            src_start_f = written / ratio
            src_end_f = (written + n_out) / ratio
            need_start = int(math.floor(src_start_f))
            need_end = min(wav.frames, int(math.ceil(src_end_f)) + 1)
            block = wav.read_frames(need_start, max(0, need_end - need_start))
            if len(block) == 0:
                block = np.zeros((1, 2), dtype=np.float32)
            xs = src_start_f + np.arange(n_out) / ratio - need_start
            xs = np.clip(xs, 0, len(block) - 1)
            lo = np.floor(xs).astype(np.int64)
            hi = np.minimum(lo + 1, len(block) - 1)
            frac = (xs - lo).astype(np.float32)[:, None]
            out = block[lo] * (1 - frac) + block[hi] * frac
            w.write(out[:, :out_ch].astype(np.float32))
            written += n_out
            if progress:
                progress(written / max(1, total_out))
    return total_out

def decode_mp3_streaming(src_path, dst_path, target_sr, progress=None):
    """MP3 → 暫存 float wav，保留真實聲道數。回傳 (frames, channels)。"""
    import miniaudio
    channels = 2
    try:
        info = miniaudio.get_file_info(src_path)
        channels = 1 if int(getattr(info, "nchannels", 2)) == 1 else 2
    except Exception:
        pass
    frames = 0
    with WavWriter(dst_path, target_sr, channels, float_fmt=True) as w:
        try:
            stream = miniaudio.stream_file(
                src_path, output_format=miniaudio.SampleFormat.FLOAT32,
                nchannels=channels, sample_rate=target_sr)
            for chunk in stream:
                a = np.frombuffer(bytes(chunk), dtype="<f4").reshape(-1, channels)
                w.write(a)
                frames += len(a)
        except Exception:
            decoded = miniaudio.decode_file(
                src_path, output_format=miniaudio.SampleFormat.FLOAT32,
                nchannels=channels, sample_rate=target_sr)
            a = np.frombuffer(bytes(decoded.samples), dtype="<f4").reshape(-1, channels)
            for i in range(0, len(a), CHUNK):
                w.write(a[i:i + CHUNK])
            frames = len(a)
    return frames, channels


def wav_format_tag(path):
    """讀 WAV fmt 區塊的格式代號（1=PCM、2=Microsoft ADPCM、3=float）。"""
    with open(path, "rb") as f:
        riff = f.read(12)
        if len(riff) < 12 or riff[0:4] not in (b"RIFF", b"RF64") or riff[8:12] != b"WAVE":
            raise ValueError("不是有效的 WAV 檔：" + path)
        while True:
            head = f.read(8)
            if len(head) < 8:
                break
            cid, size = head[0:4], struct.unpack("<I", head[4:8])[0]
            if cid == b"fmt ":
                data = f.read(min(size, 64))
                if len(data) < 16:
                    raise ValueError("WAV 檔頭不完整（fmt 區塊太短）：%s" % path)
                tag, channels, rate = struct.unpack("<HHI", data[0:8])
                block_align, bits = struct.unpack("<HH", data[12:16])
                samples_per_block = (struct.unpack("<H", data[18:20])[0]
                                     if len(data) >= 20 else 0)
                return tag, channels, rate, block_align, bits, samples_per_block
            f.seek(size + (size % 2), 1)
    raise ValueError("WAV 檔缺少 fmt 區塊：" + path)

def _adpcm_decode_blocks(raw, channels, block_align, samples_per_block):
    """Microsoft ADPCM 資料 bytes → (frames, channels) float32。區塊向量化。"""
    nblocks = len(raw) // block_align
    if nblocks == 0:
        return np.zeros((0, channels), dtype=np.float32)
    blocks = np.frombuffer(raw[:nblocks * block_align],
                           dtype=np.uint8).reshape(nblocks, block_align)
    header = 7 * channels
    s1 = np.zeros((nblocks, channels), dtype=np.int32)
    s2 = np.zeros((nblocks, channels), dtype=np.int32)
    delta = np.zeros((nblocks, channels), dtype=np.int32)
    pred_idx = np.zeros((nblocks, channels), dtype=np.int32)
    for ch in range(channels):
        pred_idx[:, ch] = np.minimum(blocks[:, ch], 6)
        delta[:, ch] = blocks[:, channels + 2 * ch].astype(np.int32) | \
            (blocks[:, channels + 2 * ch + 1].astype(np.int32) << 8)
        delta[:, ch] = np.where(delta[:, ch] >= 32768,
                                delta[:, ch] - 65536, delta[:, ch])
        delta[:, ch] = np.maximum(delta[:, ch], 16)
        for arr, off in ((s1, channels + 2 * channels), (s2, channels + 4 * channels)):
            v = blocks[:, off + 2 * ch].astype(np.int32) | \
                (blocks[:, off + 2 * ch + 1].astype(np.int32) << 8)
            arr[:, ch] = np.where(v >= 32768, v - 65536, v)
    coeff1 = ADPCM_COEFF1[pred_idx]
    coeff2 = ADPCM_COEFF2[pred_idx]
    out = np.zeros((nblocks, samples_per_block, channels), dtype=np.int32)
    out[:, 0, :] = s2
    if samples_per_block > 1:
        out[:, 1, :] = s1
    data = blocks[:, header:]
    if channels == 2:
        nibbles = np.stack([data >> 4, data & 15], axis=2)  # (nb, bytes, 2)
    else:
        nibbles = np.stack([data >> 4, data & 15], axis=2).reshape(
            nblocks, -1, 1)
    steps = min(samples_per_block - 2, nibbles.shape[1])
    for i in range(steps):
        nib = nibbles[:, i, :].astype(np.int32)
        mag = np.where(nib < 8, nib, 16 - nib)
        sign = np.where(nib < 8, 1, -1)
        pred = (s1 * coeff1 + s2 * coeff2) // 256
        recon = np.clip(pred + sign * mag * delta, -32768, 32767)
        out[:, i + 2, :] = recon
        delta = np.maximum(16, delta * ADPCM_ADAPT[nib] // 256)
        s2 = s1
        s1 = recon
    return (out.reshape(-1, channels).astype(np.float32) / 32768.0)

def decode_adpcm_streaming(src_path, dst_path, progress=None):
    """Microsoft ADPCM wav → 暫存 float wav（串流，不整檔載入）。回傳 (frames, rate)。"""
    tag, channels, rate, block_align, bits, spb = wav_format_tag(src_path)
    if tag != 2 or channels not in (1, 2) or block_align <= 0:
        raise ValueError("不支援的 ADPCM 格式（聲道 %d、block %d）：%s"
                         % (channels, block_align, src_path))
    if spb <= 0:
        spb = (block_align - 7 * channels) * 2 // channels + 2
    frames = 0
    total_bytes = max(1, os.path.getsize(src_path))
    with open(src_path, "rb") as f, WavWriter(dst_path, rate, channels, float_fmt=True) as w:
        f.read(12)
        while True:
            head = f.read(8)
            if len(head) < 8:
                break
            cid, size = head[0:4], struct.unpack("<I", head[4:8])[0]
            if cid != b"data":
                f.seek(size + (size % 2), 1)
                continue
            remaining = size
            while remaining > 0:
                want = min(remaining, block_align * 1024)
                raw = f.read(want)
                if not raw:
                    break
                remaining -= len(raw)
                block = _adpcm_decode_blocks(raw, channels, block_align, spb)
                w.write(block)
                frames += len(block)
                if progress:
                    progress(min(1.0, f.tell() / total_bytes))
            break
    return frames, rate

def import_audio_file(project, path, temp_dir, progress=None):
    ext = os.path.splitext(path)[1].lower()
    os.makedirs(temp_dir, exist_ok=True)
    if ext == ".mp3":
        dst = os.path.join(temp_dir, "import-%s.wav" % uuid.uuid4().hex[:10])
        frames, channels = decode_mp3_streaming(path, dst, project.sample_rate, progress)
        return project.add_source(dst, project.sample_rate, frames,
                                  os.path.basename(path), channels=channels)
    tag, _ch, _rate, _ba, _bits, _spb = wav_format_tag(path)
    if tag == 2:  # Microsoft ADPCM（單／雙聲道）：解碼成暫存 wav 再載入
        dst = os.path.join(temp_dir, "import-%s.wav" % uuid.uuid4().hex[:10])
        frames, rate = decode_adpcm_streaming(path, dst, progress)
        if rate != project.sample_rate:
            dst2 = os.path.join(temp_dir, "import-%s.wav" % uuid.uuid4().hex[:10])
            frames = convert_wav_streaming(dst, dst2, project.sample_rate, progress)
            dst = dst2
        return project.add_source(dst, project.sample_rate, frames,
                                  os.path.basename(path), channels=_ch)
    wav = WavSource(path)
    if wav.sample_rate == project.sample_rate and wav.channels <= 2:
        return project.add_source(path, wav.sample_rate, wav.frames, os.path.basename(path))
    dst = os.path.join(temp_dir, "import-%s.wav" % uuid.uuid4().hex[:10])
    frames = convert_wav_streaming(path, dst, project.sample_rate, progress)
    return project.add_source(dst, project.sample_rate, frames, os.path.basename(path))

def export_project(project, path, fmt="wav", bits=16, float_fmt=False, progress=None, adpcm=False, channels=2):
    total = project.duration_frames
    if total <= 0:
        raise ValueError("專案是空的，沒有可匯出的音訊。")
    def mix_block(pos, n):
        block = np.clip(project.read_mix_range(pos, n), -1.0, 1.0)
        if channels == 1:
            block = block.mean(axis=1, keepdims=True)
        return block
    if fmt == "mp3":
        import lameenc
        enc = lameenc.Encoder()
        enc.set_bit_rate(192)
        enc.set_in_sample_rate(project.sample_rate)
        enc.set_channels(channels)
        enc.set_quality(2)
        with open(path, "wb") as f:
            pos = 0
            while pos < total:
                n = min(CHUNK, total - pos)
                block = mix_block(pos, n)
                pcm = np.round(block * 32767.0).astype("<i2").tobytes()
                data = enc.encode(pcm)
                if data:
                    f.write(data)
                pos += n
                if progress:
                    progress(pos / total)
            tail = enc.flush()
            if tail:
                f.write(tail)
    elif adpcm:
        with AdpcmWriter(path, project.sample_rate, channels=channels) as w:
            pos = 0
            while pos < total:
                n = min(CHUNK, total - pos)
                w.write(mix_block(pos, n))
                pos += n
                if progress:
                    progress(pos / total)
    else:
        with WavWriter(path, project.sample_rate, channels, bits=16) as w:
            pos = 0
            while pos < total:
                n = min(CHUNK, total - pos)
                w.write(mix_block(pos, n))
                pos += n
                if progress:
                    progress(pos / total)
    return total

HELP_TEXT = """cool26 1.16 使用說明


1. 第一次啟動會請你選擇暫存資料夾（錄音、效果渲染、自動儲存都放這裡）。
建議選 D 槽等空間較大的位置，避免擠爆 C 槽。之後可在「選項 → 設定暫存資料夾」更改。
2. 開啟新專案時先選軌道數量：單軌（1 軌，純人聲錄音）或雙軌（2 軌，人聲＋配樂剪輯）。
進入後仍可用「檔案 → 新增音訊軌道」加到上限 2 軌。
3. 按紅色圓圈錄音、綠色三角形播放、空白鍵暫停、方形鍵停止。
4. 儲存檔案時會自動把各音軌混音（mix）匯出成立體聲 wav 或 mp3。


- 新增音訊軌道：上限 2 軌。所有錄音共用同一個輸入來源，不需雙麥克風。
第 1 軌是主錄音軌，第 2 軌可匯入配樂對軌。軌道與匯出皆為 Stereo 立體聲。
- 開啟電腦音訊檔案：支援 .wav（Windows PCM 與 Microsoft ADPCM，單聲道／雙聲道皆可）、
.mp3，會插入到目前作用軌的定位線位置。讀檔保留真實聲道數：雙聲道在軌道內
以上（L）下（R）兩條波形顯示，單聲道顯示一條波形，軌道標籤與狀態列會標示 Mono／Stereo。
- 拖放開啟：從檔案總管把 .wav／.mp3 直接拖到空白軌道放開即載入；
  軌道已有音檔時不會覆蓋，會跳提示。
- 儲存檔案：自動混音匯出，聲道可選單聲道 Mono（真正混音壓平為 1 聲道）或
立體聲 Stereo（2 聲道，預設），.wav 與 .mp3 都適用。.wav 編碼二選一：
Windows PCM（16-bit，預設）或 Microsoft ADPCM（4-bit 壓縮，檔案約為 PCM 的四分之一）；
.mp3 為標準格式。
- 長音檔支援：非破壞性剪輯（只記錄時間索引）＋硬碟串流讀取＋波形縮圖快取，
開啟或編輯長達 5 小時的音檔不會整檔載入記憶體。


- 復原 Ctrl+Z、重做 Ctrl+Y（或 Ctrl+Shift+Z）
- 複製 Ctrl+C、剪下 Ctrl+X
- 插入貼上 Ctrl+V：從定位線切開、後方音訊往後順延，剪貼簿音訊插入中間（不覆蓋）
- 混音貼上 Ctrl+Shift+V：原音訊位置長度不動，剪貼簿音訊疊加混音到定位線位置
  （第二列有「插入貼上」「混音貼上」兩顆獨立圖示；複製內容跨 cool26 視窗共用，
  可開第二個視窗複製音效再切回來貼上）
- 分割 Ctrl+K（在定位線處把片段切開）
- 合併 Ctrl+M（合併同一條音軌上相鄰或目前選取的兩段，可 Ctrl+Z 復原）
- 書籤：標註目前定位線時間（格式 00:00:00），音軌上下方出現紅色箭頭；
「編輯 → 書籤管理」可跳到或刪除書籤。
- Delete：刪除反白選取區間（後方片段自動左移補齊）。


- 錄音 Ctrl+R（紅色實心圓）：固定單聲道 Mono 錄音，只錄 1 條波形（依輸入聲道設定
擷取 Input 1 或 Input 2，Stereo 模式取左聲道，不與靜音聲道平均），串流寫入暫存資料夾，
即時顯示波形。開啟外部雙聲道音檔與存檔選 Stereo 的能力不受影響。
- 播放：綠色 Play；暫停：Space 空白鍵；停止：方形鍵（定位線回到播放起點）。
- 放大／縮小：滑鼠在音軌編輯區時，滾輪往上＝時間軸水平放大、往下＝縮小，
以滑鼠位置為中心。播錄選單也有放大／縮小。

（先反白選取區間；未反白時套用到定位線所在的整段片段；全部可 Ctrl+Z 復原）
- 相對音量調整（Gain %）：以選區原本音量為 100%，輸入或拉滑桿增益／衰減至 N%。
- 最大聲基準音量調整（Normalize / Peak %）：偵測選區最大聲峰值作為 100% 基準，
再增益／衰減至 N%，並自動避免超過滿刻度破音（預設值會把峰值拉到約 95%）。
- 回音：小視窗調整 Ratio（回授比例）、Delay（延遲毫秒）、Initial Echo Volume（第一次回音音量）。
- 淡入／淡出：小視窗拉桿調整淡入／淡出的比例（佔選區長度的百分比）。
- 變更速度（變速不變調）：
* 選單小視窗：顯示反白區間原長度（00:00:00），輸入目標長度（00:00:00）按「執行」，
自動換算倍率調整速度。整段要調速就整段反白，部份要調速就部份反白。
* 波形拖曳：每段音訊右下角 15×15px 把手，游標變左右雙箭頭（↔），
往右拉＝拉長變慢、往左推＝縮短變快，游標旁即時顯示倍率（如 1.25x）。
- 噪音抑制（四步驟）：第一步反白一小段純噪音樣本 → 第二步按「取得噪音特徵」，
調整噪音抑制（dB）、靈敏度、頻率平滑化（頻帶）→ 第三步反白要降噪的區域 → 第四步按執行。


- 取樣率：22050 / 44100（預設）/ 48000 / 96000 Hz（新專案生效）。
- Device 來源選擇：預設跟隨 Windows 系統預設輸入（麥克風）與輸出（喇叭／耳機），
也可手動下拉切換。裝置清單優先顯示 Windows WASAPI 後端（標示 [WASAPI]），
切換內建麥克風與外接錄音介面較穩定、取樣率較正確；裝置以名稱記住，
介面插拔造成順序改變也不會抓錯，沒接上時自動跟隨系統預設。
- 輸入聲道選擇（選項 → Device）：Stereo（1+2 雙聲道）／
Mono（僅抓取 Input 1 / 左聲道）／Mono（僅抓取 Input 2 / 右聲道）。
單支麥克風插在錄音介面（例如 Focusrite Scarlett 2i2）單一孔時請選對應的 Mono，
聲音會置中送到左右聲道，不會被另一聲道的靜音稀釋音量。預設 Mono Input 1。
- 軟體輸入增益 Input Gain：VU 音量表右邊的滑桿，0 dB ～ +24 dB（預設 0 dB），
錄音中也可即時調整。專業錄音介面原始訊號偏小時往右拉補償，
拉到 VU 常進紅區表示太大了，請往回拉一點避免爆音。
- 使用說明：本視窗。About：程式名稱與版本。
- 設定暫存資料夾：隨時更改暫存路徑，附「清除過期暫存檔」按鈕。
- 按錄音鍵沒反應：先確認暫存資料夾已選好（選項 → 設定暫存資料夾），
再到「選項 → Device 來源選擇」確認輸入裝置與聲道（單支麥克風選 Mono Input 1）；
Windows「設定 → 隱私權 → 麥克風」也要允許桌面應用程式存取麥克風。
- 自動儲存：每 60 秒與每次編輯後自動儲存進度索引到暫存資料夾；
下次啟動若有自動儲存檔，會詢問是否還原上次進度。

（各區域互不衝突）
- 時間尺：點任一秒，黃色虛線定位線移到該處並從該秒開始播放。
- 音軌上下邊界（約 6px）：游標變上下雙箭頭（↕），拖曳拉高／縮小軌道高度，
波形等比例垂直縮放（僅視覺，不影響音量）。
- 波形中央音量包絡線（半透明細線，代表 100% / 0 dB）：游標變 ↕，
往上拉增益（至軌頂）、往下拉衰減（至軌底＝靜音），
波形高度與百分比／dB 旁註即時變化。
- 音訊右下角（15×15px）：游標變 ↔，左右拖曳調整該段速度。
- 其餘波形區：單點＝移動黃色虛線定位線；按住左鍵拖曳＝反白選取區間。
- 音軌最下方邊緣底部中央握把條：游標變張開的手，按住拖曳變緊握的手，
可移動該段音源（可跨軌），靠近其他片段邊緣／定位線／書籤時磁性貼齊並顯示對齊線。
- 書籤：音軌上下方紅色箭頭標記。
- 點兩下片段：反白選取該整段音訊片段。
- Shift＋左鍵點擊另一片段：從原選取片段到點擊片段之間（含頭尾）
所有片段連續反白，可一起移動（拖底部握把）、複製、刪除或套用效果。
- 底噪波形以較淺的藍色顯示，主波形為深藍色，方便分辨人聲與底噪。


第一列文字工具列（檔案／編輯／播錄／效果／選項）；第二列彩色圖示工具列；
第三列音軌編輯區（上方時間尺）；第四列左邊播錄圖示、右邊總長度與反白區長度；
第五列 VU 音量表（綠／黃／紅，待機時靜止歸零）。


- 來賓音量太小：先用噪音抑制降底噪，再用相對音量或 Normalize 拉大與主持人齊平，
底噪才不會跟著變大。音樂過大時反白音樂段往下拉音量包絡線即可壓小。
- 效果與剪輯都是非破壞性的，原檔不動，隨時 Ctrl+Z 復原。
"""

# ---------------- GUI ----------------
def _config_dir():
    d = os.path.join(os.path.expanduser("~"), ".cool26")
    os.makedirs(d, exist_ok=True)
    return d

def load_config():
    path = os.path.join(_config_dir(), "config.json")
    try:
        with open(path, "r", encoding="utf-8") as f:
            return json.load(f)
    except Exception:
        return {}

def save_config(cfg):
    path = os.path.join(_config_dir(), "config.json")
    with open(path, "w", encoding="utf-8") as f:
        json.dump(cfg, f, ensure_ascii=False, indent=2)

def default_temp_dir():
    docs = os.path.join(os.path.expanduser("~"), "Documents")
    base = docs if os.path.isdir(docs) else os.path.expanduser("~")
    return os.path.join(base, "cool26-temp")

def run_gui(argv=None):
    import tkinter as tk
    from tkinter import filedialog, messagebox, ttk

    argv = argv or []
    test_mode = os.environ.get("COOL26_TEST") == "1"
    cfg = load_config()
    dnd_files_type = None
    try:
        from tkinterdnd2 import TkinterDnD, DND_FILES
        root = TkinterDnD.Tk()
        dnd_files_type = DND_FILES
    except Exception:
        root = tk.Tk()
    root.title("未命名 - cool26 " + VERSION)
    root.geometry("960x520")
    root.minsize(560, 230)
    root.configure(bg="#a9acc2")
    if IS_WINDOWS:
        try:
            _ico = os.path.join(os.path.dirname(os.path.abspath(__file__)), "cool26.ico")
            if os.path.exists(_ico):
                root.iconbitmap(_ico)
        except Exception:
            pass
    def _report_callback_exception(exc_type, exc, tb):
        import traceback
        detail = "".join(traceback.format_exception(exc_type, exc, tb))
        try:
            with open(os.path.join(_config_dir(), "cool26-error.log"),
                      "a", encoding="utf-8") as f:
                f.write(detail + "\n")
        except Exception:
            pass
        try:
            messagebox.showerror(
                "cool26 發生錯誤",
                "程式遇到問題，已記錄下來。\n\n%s\n請把這個畫面截圖傳給凱子。" % exc)
        except Exception:
            pass
    root.report_callback_exception = _report_callback_exception
    FONT = (FONT_FAMILY, 10)
    FONT_B = (FONT_FAMILY, 10, "bold")
    FONT_S = (FONT_FAMILY, 9)

    # ---- 狀態 ----
    state = {
        "temp_dir": cfg.get("temp_dir") or "",
        "sample_rate": cfg.get("sample_rate", 44100),
        "input_device": cfg.get("input_device"),    # None = 跟隨系統預設
        "output_device": cfg.get("output_device"),
        "input_device_name": cfg.get("input_device_name"),
        "input_device_hostapi": cfg.get("input_device_hostapi"),
        "output_device_name": cfg.get("output_device_name"),
        "output_device_hostapi": cfg.get("output_device_hostapi"),
        "input_channel_mode": cfg.get("input_channel_mode")
            if cfg.get("input_channel_mode") in ("stereo", "mono1", "mono2") else "mono1",
        "input_gain_db": max(0.0, min(INPUT_GAIN_MAX_DB,
                                      float(cfg.get("input_gain_db") or 0.0))),
        "px_per_sec": 50.0, "view_start": 0,
        "undo": [], "redo": [], "clipboard": [],
        "playing": False, "paused": False, "recording": False,
        "play_stream": None, "rec_stream": None, "play_start_frame": 0,
        "vu_level": 0.0, "peaks": {}, "peaks_loading": set(),
        "drag": None, "snap_x": None, "hover_label": None,
        "rec": None, "denoise": {"profile": None, "sample": None},
        "dirty": False, "track_height_manual": False,
        "select_anchor": None, "keep_selection": False,
    }
    project = Project(state["sample_rate"], 2 if test_mode else 1)
    if test_mode:
        state["temp_dir"] = os.environ.get("COOL26_TEMP") or "/tmp/cool26-temp"
        os.makedirs(state["temp_dir"], exist_ok=True)

    # ---- 標題列（#7474f7 白字，檔名 - cool26）----
    title_bar = tk.Frame(root, bg="#7474f7", height=34)
    title_bar.pack(fill="x")
    title_label = tk.Label(title_bar, text="未命名 - cool26 " + VERSION,
                           bg="#7474f7", fg="#FFFFFF", font=(FONT_FAMILY, 12, "bold"))
    title_label.pack(side="left", padx=12, pady=5)
    status_label = tk.Label(title_bar, text="", bg="#7474f7", fg="#FFFFFF", font=FONT_S)
    status_label.pack(side="right", padx=12)

    def set_status(text):
        status_label.config(text=text)

    def refresh_title():
        text = "%s - cool26 %s" % (project.filename, VERSION)
        title_label.config(text=text)
        root.title(text)

    # ---- Undo / autosave ----
    def update_undo_redo_state():
        """復原/重做圖示與選單的啟用狀態，隨堆疊是否有資料即時更新。"""
        can_undo = bool(state["undo"]); can_redo = bool(state["redo"])
        for key, enabled in (("undo_btn", can_undo), ("redo_btn", can_redo)):
            btn = state.get(key)
            if btn is not None:
                btn.config(state="normal" if enabled else "disabled",
                           disabledforeground="#9AA0B8")
        menu = state.get("edit_menu")
        if menu is not None:
            menu.entryconfig(0, state="normal" if can_undo else "disabled")
            menu.entryconfig(1, state="normal" if can_redo else "disabled")
    def push_undo():
        backup = history_push(state["undo"], state["redo"], project.snapshot())
        state["dirty"] = True
        schedule_autosave()
        update_undo_redo_state()
        return backup
    def rollback_push_undo(backup):
        """操作失敗或沒有真的變更時，撤銷剛才的 push_undo，redo 不被誤清。"""
        if state["undo"]:
            state["undo"].pop()
        state["redo"][:] = backup or []
        update_undo_redo_state()

    def autosave_path():
        # 每個視窗一份 autosave，多開 cool26 不會互相覆蓋進度
        return os.path.join(state["temp_dir"], "autosave-%d.json" % os.getpid()) if state["temp_dir"] else None
    def latest_autosave_path():
        if not state["temp_dir"] or not os.path.isdir(state["temp_dir"]):
            return None
        cands = [os.path.join(state["temp_dir"], n) for n in os.listdir(state["temp_dir"])
                 if n.startswith("autosave") and n.endswith(".json")]
        return max(cands, key=os.path.getmtime) if cands else None

    def do_autosave():
        p = autosave_path()
        if not p or project.duration_frames == 0:
            return
        try:
            os.makedirs(state["temp_dir"], exist_ok=True)
            with open(p, "w", encoding="utf-8") as f:
                json.dump(project.to_json(), f, ensure_ascii=False)
        except Exception:
            pass

    autosave_job = [None]
    def schedule_autosave():
        if autosave_job[0]:
            root.after_cancel(autosave_job[0])
        autosave_job[0] = root.after(3000, do_autosave)

    def autosave_tick():
        do_autosave()
        root.after(60000, autosave_tick)

    # ---- 版面：圖示列 / 音軌區 / 播錄列 / VU ----
    icon_bar = tk.Frame(root, bg="#a9acc2")
    icon_bar.pack(fill="x", padx=6, pady=(4, 2))

    track_frame = tk.Frame(root, bg="#a9acc2")
    track_frame.pack(fill="both", expand=True, padx=6, pady=2)
    track_frame.rowconfigure(0, weight=1)
    track_frame.columnconfigure(0, weight=1)
    vscroll = ttk.Scrollbar(track_frame, orient="vertical")
    canvas = tk.Canvas(track_frame, bg="#E5E7F0", height=120, highlightthickness=1,
                       highlightbackground="#9999DD",
                       yscrollcommand=vscroll.set)
    vscroll.config(command=canvas.yview)
    hscroll = ttk.Scrollbar(track_frame, orient="horizontal")
    canvas.grid(row=0, column=0, sticky="nsew")
    vscroll.grid(row=0, column=1, sticky="ns")
    hscroll.grid(row=1, column=0, sticky="ew")

    transport = tk.Frame(root, bg="#a9acc2")
    transport.pack(fill="x", padx=6, pady=2)
    time_label = tk.Label(transport, text="總長度 00:00:00　反白區 00:00:00　定位 00:00:00",
                          bg="#a9acc2", font=FONT_B)
    time_label.pack(side="right", padx=8)

    vu_frame = tk.Frame(root, bg="#a9acc2")
    vu_frame.pack(fill="x", padx=6, pady=(0, 6))
    tk.Label(vu_frame, text="VU", bg="#a9acc2", font=FONT_S).pack(side="left")
    # 軟體輸入增益（Input Gain）滑桿：0~+24 dB，錄音中可即時調整
    gain_frame = tk.Frame(vu_frame, bg="#a9acc2")
    gain_frame.pack(side="right", padx=(6, 0))
    tk.Label(gain_frame, text="Input Gain", bg="#a9acc2", font=FONT_S).pack(side="left")
    gain_value_label = tk.Label(gain_frame, text="+%.0f dB" % state["input_gain_db"],
                                bg="#a9acc2", font=FONT_S, width=7)
    gain_save_job = [None]
    def on_input_gain(value):
        state["input_gain_db"] = float(value)
        gain_value_label.config(text="+%.0f dB" % state["input_gain_db"])
        if gain_save_job[0]:
            root.after_cancel(gain_save_job[0])
        def _save_gain():
            cfg["input_gain_db"] = state["input_gain_db"]; save_config(cfg)
        gain_save_job[0] = root.after(600, _save_gain)
    gain_scale = tk.Scale(gain_frame, from_=0, to=INPUT_GAIN_MAX_DB, resolution=1,
                          orient="horizontal", length=150, showvalue=False,
                          bg="#a9acc2", highlightthickness=0, troughcolor="#AAAADD",
                          activebackground="#7474f7", command=on_input_gain)
    gain_scale.set(state["input_gain_db"])
    gain_scale.pack(side="left", padx=2)
    gain_value_label.pack(side="left")
    vu_canvas = tk.Canvas(vu_frame, height=22, bg="#2B2B3A", highlightthickness=0)
    vu_canvas.pack(fill="x", expand=True, padx=4)
    vu_segments = []
    def draw_vu_base():
        vu_canvas.delete("all"); vu_segments.clear()
        w = max(200, vu_canvas.winfo_width())
        n = 40; seg_w = (w - 8) / n
        for i in range(n):
            frac = i / n
            color = "#27AE60" if frac < 0.65 else ("#F1C40F" if frac < 0.85 else "#E74C3C")
            item = vu_canvas.create_rectangle(4 + i * seg_w + 1, 4, 4 + (i + 1) * seg_w - 1, 18,
                                              fill="#444455", outline="")
            vu_segments.append((item, color))
    def set_vu(level):
        # 只更新變化的 segment，不清空畫布，避免閃爍
        state["vu_level"] = level
        lit = int(round(min(1.0, level) * len(vu_segments)))
        for i, (item, color) in enumerate(vu_segments):
            vu_canvas.itemconfig(item, fill=color if i < lit else "#444455")
    vu_canvas.bind("<Configure>", lambda e: (draw_vu_base(), set_vu(state["vu_level"])))
    # 播錄列與 VU 先固定在底部，迷你視窗時編輯區縮小也不會把錄音鍵推出視窗
    for _w in (transport, vu_frame, track_frame):
        _w.pack_forget()
    vu_frame.pack(side="bottom", fill="x", padx=6, pady=(0, 6))
    transport.pack(side="bottom", fill="x", padx=6, pady=2)
    track_frame.pack(side="top", fill="both", expand=True, padx=6, pady=2)

    # ---- 座標換算 ----
    HEADER_W = 64
    def frame_to_x(frame):
        return HEADER_W + (frame - state["view_start"]) / project.sample_rate * state["px_per_sec"]
    def x_to_frame(x):
        return int(state["view_start"] + (x - HEADER_W) / state["px_per_sec"] * project.sample_rate)
    def track_tops():
        tops = []; y = RULER_H
        for i, t in enumerate(project.tracks):
            tops.append(y); y += t.height + (TRACK_GAP if i < len(project.tracks) - 1 else 0)
        return tops
    def track_at_y(y):
        tops = track_tops()
        for i, t in enumerate(project.tracks):
            if tops[i] <= y < tops[i] + t.height:
                return i
        return None

    def ensure_peaks(source):
        if source.id in state["peaks"] or source.id in state["peaks_loading"]:
            return
        if state["recording"] and state["rec"] and source.id == state["rec"]["source_id"]:
            return
        state["peaks_loading"].add(source.id)
        def work():
            try:
                peaks = build_peaks(source.path, state["temp_dir"])
                state["peaks"][source.id] = peaks
            except Exception:
                pass
            state["peaks_loading"].discard(source.id)
            root.after(0, redraw)
        threading.Thread(target=work, daemon=True).start()

    # ---- 繪製音軌區 ----
    def redraw():
        canvas.delete("all")
        w = max(400, canvas.winfo_width()); h = max(200, canvas.winfo_height())
        sr = project.sample_rate
        view_end = x_to_frame(w)
        # 時間尺
        canvas.create_rectangle(0, 0, w, RULER_H, fill="#E5E7F0", outline="")
        # 依縮放決定刻度間隔
        for step in (1, 2, 5, 10, 30, 60, 120, 300, 600):
            if step * state["px_per_sec"] >= 70:
                break
        first_sec = max(0, int(state["view_start"] / sr // step * step))
        sec = first_sec
        while True:
            x = frame_to_x(sec * sr)
            if x > w:
                break
            if x >= HEADER_W:
                canvas.create_line(x, RULER_H - 8, x, RULER_H, fill="#6666AA")
                canvas.create_text(x + 3, 9, text=fmt_hms(sec), anchor="w",
                                   font=(FONT_FAMILY, 8), fill="#333366")
            sec += step
        tops = track_tops()
        for ti, track in enumerate(project.tracks):
            top = tops[ti]; bottom = top + track.height; mid = (top + bottom) / 2
            canvas.create_rectangle(0, top, w, bottom, fill="#D8DBE8", outline="#B9BCD2")
            canvas.create_rectangle(0, top, HEADER_W, bottom,
                                    fill="#BFC4DE" if ti == project.active_track else "#D8DBE8",
                                    outline="#9999DD")
            canvas.create_text(HEADER_W / 2, mid - 10, text="第 %d 軌" % (ti + 1),
                               font=FONT_B, fill="#333366")
            canvas.create_text(HEADER_W / 2, mid + 12,
                               text="主錄音" if ti == 0 else "配樂", font=FONT_S, fill="#555588")
            _chan_label = ""
            for _c in track.clips:
                _src = project.sources.get(_c.source_id)
                if _src is not None:
                    _chan_label = "Mono" if getattr(_src, "channels", 2) == 1 else "Stereo"
                    break
            if _chan_label and track.height >= 90:
                canvas.create_text(HEADER_W / 2, mid + 30, text=_chan_label,
                                   font=(FONT_FAMILY, 8, "bold"),
                                   fill="#7474f7")
            # 選取區
            if project.selection and project.selection[0] == ti:
                _, s, e = project.selection
                canvas.create_rectangle(frame_to_x(s), top, frame_to_x(e), bottom,
                                        fill="#EFF2F9", outline="")
            for clip in track.clips:
                if clip.timeline_end < state["view_start"] or clip.timeline_start > view_end:
                    continue
                x0 = max(HEADER_W, frame_to_x(clip.timeline_start))
                x1 = min(w, frame_to_x(clip.timeline_end))
                if x1 <= x0:
                    continue
                _sel = project.selection
                _is_selected = bool(_sel and _sel[0] == ti and
                                    _sel[1] <= clip.timeline_start and
                                    clip.timeline_end <= _sel[2])
                canvas.create_rectangle(x0, top + 2, x1, bottom - 2, fill="#D8DBE8",
                                        outline="#2E6BE6" if _is_selected else "#A9ACC2",
                                        width=3 if _is_selected else 1)
                # 反白區背景（畫在波形下方，藍色波形保持清晰）
                if _sel and _sel[0] == ti:
                    sx0 = max(x0, frame_to_x(_sel[1]))
                    sx1 = min(x1, frame_to_x(_sel[2]))
                    if sx1 > sx0:
                        canvas.create_rectangle(sx0, top + 2, sx1, bottom - 2,
                                                fill="#EFF2F9", outline="")
                source = project.sources.get(clip.source_id)
                gain = clip.gain
                amp = (track.height / 2 - 8) * min(gain, 2.0)
                # 波形
                is_rec = state["recording"] and state["rec"] and clip.source_id == state["rec"]["source_id"]
                if is_rec:
                    blocks = state["rec"]["peak_blocks"]
                    for bx in range(int(x0), int(x1)):
                        frame = x_to_frame(bx)
                        rel = frame - clip.timeline_start + clip.src_start
                        bi = rel // PEAK_BLOCK
                        if 0 <= bi < len(blocks):
                            mn, mx = blocks[bi]
                            color = "#9A9AE8" if max(abs(mn), abs(mx)) < 0.08 else "#0000CC"
                            canvas.create_line(bx, mid - mx * amp, bx, mid - mn * amp + 1, fill=color)
                elif source is not None:
                    ensure_peaks(source)
                    peaks = state["peaks"].get(source.id)
                    if peaks is not None and len(peaks):
                        for bx in range(int(x0), int(x1)):
                            f0 = x_to_frame(bx); f1 = x_to_frame(bx + 1)
                            rel0 = clip.src_start + (f0 - clip.timeline_start)
                            rel1 = clip.src_start + (f1 - clip.timeline_start)
                            b0 = max(0, rel0 // PEAK_BLOCK)
                            b1 = min(len(peaks), max(b0 + 1, (rel1 + PEAK_BLOCK - 1) // PEAK_BLOCK))
                            seg = peaks[b0:b1]
                            if len(seg) == 0:
                                continue
                            if getattr(source, "channels", 2) == 2:
                                half_amp = amp / 2
                                for ch, cy in ((0, top + track.height / 4),
                                               (1, bottom - track.height / 4)):
                                    mn = float(seg[:, 0, ch].min())
                                    mx = float(seg[:, 1, ch].max())
                                    color = ("#9A9AE8" if max(abs(mn), abs(mx)) < 0.08
                                             else "#0000CC")
                                    y_top = cy - mx * half_amp
                                    y_bot = cy - mn * half_amp
                                    canvas.create_line(bx, y_top, bx,
                                                       max(y_bot, y_top + 1), fill=color)
                            else:
                                mn = float(seg[:, 0, :].min()); mx = float(seg[:, 1, :].max())
                                color = "#9A9AE8" if max(abs(mn), abs(mx)) < 0.08 else "#0000CC"
                                y_top = mid - mx * amp; y_bot = mid - mn * amp
                                canvas.create_line(bx, y_top, bx, max(y_bot, y_top + 1), fill=color)
                    else:
                        canvas.create_line(x0, mid, x1, mid, fill="#9A9AE8")
                # 音量包絡線（中央半透明細線；增益改變時位置移動）
                env_y = mid - (gain - 1.0) * (track.height / 2 - 4)
                env_y = max(top + 3, min(bottom - 3, env_y))
                canvas.create_line(x0, env_y, x1, env_y, fill="#7B68EE", width=2, stipple="gray50")
                if abs(gain - 1.0) > 0.001:
                    db = 20 * math.log10(gain) if gain > 0 else -60
                    canvas.create_text(x0 + 4, top + 12, anchor="w",
                                       text="%d%% (%+.1f dB)" % (round(gain * 100), db),
                                       font=(FONT_FAMILY, 8), fill="#5A4FB0")
                if source is not None and getattr(source, "channels", 2) == 2:
                    canvas.create_text(x0 + 4, top + 12, anchor="w", text="L",
                                       font=(FONT_FAMILY, 8, "bold"), fill="#7474f7")
                    canvas.create_text(x0 + 4, mid + 12, anchor="w", text="R",
                                       font=(FONT_FAMILY, 8, "bold"), fill="#7474f7")
                canvas.create_text(x0 + 4, bottom - 24, anchor="w", text=clip.name[:28],
                                   font=(FONT_FAMILY, 8), fill="#666688")
                # 變速把手（右下角 15×15）
                hx1 = frame_to_x(clip.timeline_end); hy1 = bottom - 2
                canvas.create_rectangle(hx1 - 15, hy1 - 15, hx1, hy1,
                                        fill="#7B68EE", outline="#FFFFFF")
                canvas.create_text(hx1 - 7.5, hy1 - 7.5, text="↔", fill="#FFFFFF",
                                   font=(FONT_FAMILY, 9, "bold"))
                # 移動握把條（底部中央 15px 高）
                cx = (frame_to_x(clip.timeline_start) + frame_to_x(clip.timeline_end)) / 2
                canvas.create_rectangle(cx - 32, bottom - 15, cx + 32, bottom,
                                        fill="#D9D9F5", outline="#9999DD")
                canvas.create_text(cx, bottom - 7.5, text="✥ 移動", font=(FONT_FAMILY, 8),
                                   fill="#555588")
            # 反白區左右邊界 1px 細邊框線
            if project.selection and project.selection[0] == ti:
                _, s, e = project.selection
                for _sx in (frame_to_x(s), frame_to_x(e)):
                    if HEADER_W <= _sx <= w:
                        canvas.create_line(_sx, top, _sx, bottom,
                                           fill="#7474f7", width=1)
            # 書籤紅色箭頭（音軌上下方）
            for bm in project.bookmarks:
                x = frame_to_x(bm)
                if HEADER_W <= x <= w:
                    canvas.create_polygon(x - 6, top, x + 6, top, x, top + 10, fill="#E74C3C", outline="")
                    canvas.create_polygon(x - 6, bottom, x + 6, bottom, x, bottom - 10, fill="#E74C3C", outline="")
                    canvas.create_text(x + 8, top + 8, anchor="w", text=fmt_hms(bm / sr),
                                       font=(FONT_FAMILY, 8), fill="#C0392B")
        content_h = RULER_H + sum(t.height for t in project.tracks) + \
            TRACK_GAP * max(0, len(project.tracks) - 1)
        canvas.configure(scrollregion=(0, 0, w, max(h, content_h)))
        # 定位線（黃色虛線）
        px = frame_to_x(project.playhead)
        if HEADER_W <= px <= w:
            canvas.create_line(px, 0, px, max(h, content_h), fill="#E6B800", width=2, dash=(6, 4), tags="playhead")
        if state["snap_x"] is not None:
            canvas.create_line(state["snap_x"], 0, state["snap_x"], max(h, content_h),
                               fill="#E06C75", width=2, tags="snap")
        if state["hover_label"]:
            hx, hy, text = state["hover_label"]
            canvas.create_rectangle(hx + 10, hy - 22, hx + 10 + 9 * len(text), hy - 4,
                                    fill="#333366", outline="")
            canvas.create_text(hx + 15, hy - 13, anchor="w", text=text,
                               fill="#FFFFFF", font=FONT_S)
        update_time_label()
        update_scrollbar()

    def update_time_label():
        total = project.duration_frames / project.sample_rate
        sel_len = 0
        if project.selection:
            sel_len = (project.selection[2] - project.selection[1]) / project.sample_rate
        time_label.config(text="總長度 %s　反白區 %s　定位 %s" % (
            fmt_hms(total), fmt_hms(sel_len),
            fmt_hms(project.playhead / project.sample_rate)))

    def update_scrollbar():
        total = max(project.duration_frames, x_to_frame(canvas.winfo_width()))
        if total <= 0:
            hscroll.set(0, 1); return
        start = state["view_start"] / total
        end = x_to_frame(canvas.winfo_width()) / total
        hscroll.set(max(0, start), min(1, end))

    def on_scroll(*args):
        total = max(project.duration_frames, 1)
        if args[0] == "moveto":
            state["view_start"] = max(0, int(float(args[1]) * total))
        elif args[0] == "scroll":
            state["view_start"] = max(0, state["view_start"] + int(args[1]) * project.sample_rate)
        redraw()
    hscroll.config(command=on_scroll)
    def fit_track_heights(canvas_h):
        """視窗變小時音軌自動適高：單軌最小 170px，雙軌等分；
        使用者手動拖過邊界後不再自動調整，空間不足用垂直捲軸。"""
        if state["track_height_manual"] or canvas_h <= RULER_H + 40:
            return
        avail = canvas_h - RULER_H
        if len(project.tracks) == 1:
            project.tracks[0].height = max(SINGLE_TRACK_MIN_H, min(SINGLE_TRACK_H, avail))
        else:
            each = max(90, min(DOUBLE_TRACK_H, (avail - TRACK_GAP) // 2))
            for _tr in project.tracks:
                _tr.height = each
    def on_canvas_configure(event):
        fit_track_heights(event.height)
        redraw()
    canvas.bind("<Configure>", on_canvas_configure)

    # ---- 命中測試 ----
    def clip_at(ti, frame):
        for c in project.tracks[ti].clips:
            if c.timeline_start <= frame < c.timeline_end:
                return c
        return None

    def hit_test(x, y):
        """回傳 (kind, track_idx, clip)。優先序：邊界>變速>握把>包絡線>波形。"""
        if y < RULER_H:
            return ("ruler", None, None)
        ti = track_at_y(y)
        if ti is None:
            return (None, None, None)
        tops = track_tops(); top = tops[ti]; bottom = top + project.tracks[ti].height
        if x < HEADER_W:
            return ("header", ti, None)
        if abs(y - bottom) <= 6 or abs(y - top) <= 6:
            return ("resize", ti, None)
        frame = x_to_frame(x)
        clip = clip_at(ti, frame)
        if clip is not None:
            x1 = frame_to_x(clip.timeline_end)
            if x1 - 15 <= x <= x1 and bottom - 17 <= y <= bottom:
                return ("speed", ti, clip)
            cx = (frame_to_x(clip.timeline_start) + x1) / 2
            if abs(x - cx) <= 32 and bottom - 15 <= y <= bottom:
                return ("move", ti, clip)
            mid = (top + bottom) / 2
            env_y = mid - (clip.gain - 1.0) * (project.tracks[ti].height / 2 - 4)
            if abs(y - env_y) <= 5:
                return ("envelope", ti, clip)
        return ("wave", ti, clip)

    CURSORS = {"resize": "sb_v_double_arrow", "envelope": "sb_v_double_arrow",
               "speed": "sb_h_double_arrow", "move": "hand1", "ruler": "hand2",
               "wave": "crosshair", "header": "hand2"}
    def cy(event):
        return canvas.canvasy(event.y)
    def on_motion(event):
        if state["drag"]:
            return
        kind, ti, clip = hit_test(event.x, cy(event))
        canvas.config(cursor=CURSORS.get(kind, "arrow"))

    def shift_is_down(event):
        if getattr(event, "state", 0) & 0x0001:
            return True
        if IS_WINDOWS:
            try:
                import ctypes
                return bool(ctypes.windll.user32.GetAsyncKeyState(0x10) & 0x8000)
            except Exception:
                return False
        return False
    def select_whole_clip(ti, clip):
        project.active_track = ti
        project.selection = (ti, clip.timeline_start, clip.timeline_end)
        state["select_anchor"] = (ti, clip)
        set_status("已選取整段片段（%s）" % fmt_hms(clip.length / project.sample_rate))
        redraw()
    def shift_extend_selection(ti, clip):
        anchor = state["select_anchor"]
        if anchor is None or anchor[0] != ti or anchor[1] not in project.tracks[ti].clips:
            # 沒有錨點（或不同軌）時，先把點擊的片段整段選起來當錨點
            if project.selection and project.selection[0] == ti:
                _s, _e = project.selection[1], project.selection[2]
                _inside = [c for c in project.tracks[ti].clips
                           if _s <= c.timeline_start and c.timeline_end <= _e]
                if _inside:
                    anchor = (ti, _inside[0])
                    state["select_anchor"] = anchor
            if state["select_anchor"] is None or state["select_anchor"][0] != ti:
                select_whole_clip(ti, clip)
                return
            anchor = state["select_anchor"]
        s, e, selected = clip_selection_range(project.tracks[ti].clips, anchor[1], clip)
        project.active_track = ti
        project.selection = (ti, s, e)
        set_status("已連續選取 %d 段片段（%s）" % (len(selected), fmt_hms((e - s) / project.sample_rate)))
        redraw()
    def on_double_click(event):
        kind, ti, clip = hit_test(event.x, cy(event))
        if clip is not None and ti is not None and kind in ("wave", "envelope", "move", "speed"):
            state["drag"] = None
            state["keep_selection"] = True
            select_whole_clip(ti, clip)
            return "break"
    def on_press(event):
        canvas.focus_set()
        kind, ti, clip = hit_test(event.x, cy(event))
        if clip is not None and ti is not None and kind in ("wave", "envelope", "move", "speed") \
                and shift_is_down(event):
            shift_extend_selection(ti, clip)
            return
        frame = max(0, x_to_frame(event.x))
        if kind == "ruler":
            project.playhead = frame
            redraw(); play_from(frame)
            return
        if ti is not None:
            project.active_track = ti
        if kind == "header":
            redraw(); return
        if kind == "resize":
            state["drag"] = {"kind": "resize", "ti": ti, "y0": cy(event),
                             "h0": project.tracks[ti].height}
        elif kind == "speed" and clip is not None:
            state["drag"] = {"kind": "speed", "ti": ti, "clip": clip, "x0": event.x,
                             "len0": clip.length, "new_len": clip.length}
        elif kind == "move" and clip is not None:
            _backup = push_undo()
            _group = [clip]
            _sel = project.selection
            if _sel and _sel[0] == ti and _sel[1] <= clip.timeline_start and clip.timeline_end <= _sel[2]:
                _inside = [c for c in project.tracks[ti].clips
                           if _sel[1] <= c.timeline_start and c.timeline_end <= _sel[2]]
                if len(_inside) > 1:
                    _group = _inside
            state["drag"] = {"kind": "move", "ti": ti, "clip": clip,
                             "grab_off": frame - clip.timeline_start,
                             "orig_start": clip.timeline_start, "orig_ti": ti,
                             "group": _group, "redo_backup": _backup,
                             "group_orig": {id(c): c.timeline_start for c in _group}}
            canvas.config(cursor="hand2")
        elif kind == "envelope" and clip is not None:
            _backup = push_undo()
            state["drag"] = {"kind": "envelope", "ti": ti, "clip": clip,
                             "gain0": clip.gain, "redo_backup": _backup}
            envelope_drag(event)
        elif kind == "wave":
            state["drag"] = {"kind": "select", "ti": ti, "start_frame": frame, "moved": False}
            project.playhead = frame
            redraw()

    def envelope_drag(event):
        d = state["drag"]; ti = d["ti"]; clip = d["clip"]
        tops = track_tops(); top = tops[ti]; height = project.tracks[ti].height
        mid = top + height / 2
        gain = 1.0 + (mid - cy(event)) / max(1.0, height / 2 - 4)
        clip.gain = max(0.0, min(2.0, gain))
        db = 20 * math.log10(clip.gain) if clip.gain > 0 else -60
        state["hover_label"] = (event.x, cy(event), "%d%% (%+.1f dB)" % (round(clip.gain * 100), db))
        redraw()

    def snap_frame(frame, exclude_clip=None):
        """磁性貼齊：片段邊緣／定位線／書籤，8px 內貼齊。"""
        threshold = int(8 / state["px_per_sec"] * project.sample_rate)
        candidates = [project.playhead, 0] + list(project.bookmarks)
        for t in project.tracks:
            for c in t.clips:
                if c is exclude_clip:
                    continue
                candidates += [c.timeline_start, c.timeline_end]
        best = None
        for cand in candidates:
            if abs(cand - frame) <= threshold and (best is None or abs(cand - frame) < abs(best - frame)):
                best = cand
        return best

    def on_drag(event):
        d = state["drag"]
        if not d:
            return
        frame = max(0, x_to_frame(event.x))
        if d["kind"] == "resize":
            state["track_height_manual"] = True
            _min_h = SINGLE_TRACK_MIN_H if len(project.tracks) == 1 else 90
            project.tracks[d["ti"]].height = max(_min_h, min(420, d["h0"] + cy(event) - d["y0"]))
            redraw()
        elif d["kind"] == "envelope":
            envelope_drag(event)
        elif d["kind"] == "speed":
            delta_frames = int((event.x - d["x0"]) / state["px_per_sec"] * project.sample_rate)
            d["new_len"] = max(int(project.sample_rate * 0.1), d["len0"] + delta_frames)
            rate = d["len0"] / d["new_len"]  # 往右拉長=變慢，倍率<1 顯示為速度
            state["hover_label"] = (event.x, cy(event), "%.2fx（%s）" % (rate, fmt_hms(d["new_len"] / project.sample_rate)))
            redraw()
        elif d["kind"] == "move":
            clip = d["clip"]
            target_ti = track_at_y(cy(event))
            if target_ti is None:
                target_ti = d["ti"]
            new_start = max(0, frame - d["grab_off"])
            snapped = snap_frame(new_start, clip)
            if snapped is None:
                snapped_end = snap_frame(new_start + clip.length, clip)
                if snapped_end is not None:
                    snapped = snapped_end - clip.length
            if snapped is not None:
                new_start = max(0, snapped)
                state["snap_x"] = frame_to_x(new_start)
            else:
                state["snap_x"] = None
            _group = d.get("group") or [clip]
            _delta = new_start - d["orig_start"]
            _min_start = min(d["group_orig"][id(c)] for c in _group)
            if _min_start + _delta < 0:
                _delta = -_min_start
                new_start = d["orig_start"] + _delta
            if target_ti != d["ti"]:
                for _c in _group:
                    project.tracks[d["ti"]].clips.remove(_c)
                    project.tracks[target_ti].clips.append(_c)
                d["ti"] = target_ti; project.active_track = target_ti
            for _c in _group:
                _c.timeline_start = d["group_orig"][id(_c)] + _delta
            project.tracks[d["ti"]].sort()
            if len(_group) > 1:
                project.selection = (d["ti"],
                                     min(c.timeline_start for c in _group),
                                     max(c.timeline_end for c in _group))
            state["hover_label"] = (event.x, cy(event), fmt_hms(new_start / project.sample_rate))
            redraw()
        elif d["kind"] == "select":
            if abs(frame - d["start_frame"]) > project.sample_rate * 0.02:
                d["moved"] = True
            s, e = sorted([d["start_frame"], frame])
            project.selection = (d["ti"], s, e) if e > s else None
            redraw()

    def on_release(event):
        d = state["drag"]; state["drag"] = None
        state["hover_label"] = None; state["snap_x"] = None
        canvas.config(cursor="arrow")
        if not d:
            return
        if d["kind"] == "speed":
            clip = d["clip"]
            if d["new_len"] != d["len0"]:
                rate = d["len0"] / d["new_len"]
                apply_speed(d["ti"], clip.timeline_start, clip.timeline_end, rate)
            else:
                redraw()
        elif d["kind"] in ("move", "envelope", "resize"):
            _unchanged = False
            if d["kind"] == "move":
                _unchanged = (d["clip"].timeline_start == d["orig_start"]
                              and d["ti"] == d["orig_ti"])
            elif d["kind"] == "envelope":
                _unchanged = abs(d["clip"].gain - d.get("gain0", d["clip"].gain)) < 1e-9
            if _unchanged and "redo_backup" in d:
                rollback_push_undo(d["redo_backup"])
            state["dirty"] = True; schedule_autosave(); redraw()
        elif d["kind"] == "select":
            if not d["moved"] and not state["keep_selection"]:
                project.selection = None
                state["select_anchor"] = None
            state["keep_selection"] = False
            redraw()

    canvas.bind("<Motion>", on_motion)
    canvas.bind("<ButtonPress-1>", on_press)
    canvas.bind("<Double-Button-1>", on_double_click)
    canvas.bind("<B1-Motion>", on_drag)
    canvas.bind("<ButtonRelease-1>", on_release)

    def on_wheel(event):
        # 滾輪上=放大、下=縮小，以滑鼠位置為中心
        delta = 1 if (getattr(event, "delta", 0) > 0 or event.num == 4) else -1
        center_frame = x_to_frame(event.x)
        factor = 1.2 if delta > 0 else 1 / 1.2
        state["px_per_sec"] = max(0.05, min(2000.0, state["px_per_sec"] * factor))
        state["view_start"] = max(0, int(center_frame - (event.x - HEADER_W) / state["px_per_sec"] * project.sample_rate))
        redraw()
    canvas.bind("<MouseWheel>", on_wheel)
    canvas.bind("<Button-4>", on_wheel)
    canvas.bind("<Button-5>", on_wheel)

    # ---- 通用背景工作 ----
    def run_task(title, fn, on_done=None):
        win = tk.Toplevel(root); win.title(title); win.transient(root); win.grab_set()
        win.configure(bg="#a9acc2")
        tk.Label(win, text=title + "，請稍候…", bg="#a9acc2", font=FONT).pack(padx=30, pady=(16, 6))
        bar = ttk.Progressbar(win, length=320, mode="determinate", maximum=100)
        bar.pack(padx=30, pady=(0, 16))
        def progress(frac):
            root.after(0, lambda: bar.config(value=max(0, min(100, frac * 100))))
        def work():
            try:
                result = fn(progress)
                root.after(0, lambda: (win.destroy(), on_done(result) if on_done else None))
            except Exception as exc:
                msg = str(exc)
                try:
                    import traceback
                    log_dir = os.path.expanduser("~/.cool26")
                    os.makedirs(log_dir, exist_ok=True)
                    with open(os.path.join(log_dir, "cool26-error.log"), "a", encoding="utf-8") as lf:
                        lf.write("\n=== %s ===\n" % title)
                        lf.write(traceback.format_exc())
                except Exception:
                    pass
                root.after(0, lambda: (win.destroy(),
                                       messagebox.showerror("cool26", "發生錯誤：\n" + msg)))
        threading.Thread(target=work, daemon=True).start()

    def selection_or_clip():
        """效果目標：反白區間，否則定位線所在片段。"""
        if project.selection and project.selection[2] > project.selection[1]:
            return project.selection
        ti = project.active_track
        clip = clip_at(ti, project.playhead)
        if clip is not None:
            return (ti, clip.timeline_start, clip.timeline_end)
        if project.duration_frames > 0:
            return (ti, 0, project.tracks[ti].end)
        return None

    def apply_processor(name, make_processor):
        target = selection_or_clip()
        if not target:
            messagebox.showinfo("cool26", "請先反白選取要處理的區間。"); return
        ti, s, e = target
        push_undo()
        def fn(progress):
            proc = make_processor(ti, s, e)
            return render_effect(project, ti, s, e, proc, state["temp_dir"], name)
        def done(result):
            src, frames = result
            replace_range_with_source(project, ti, s, e, src, frames)
            project.selection = (ti, s, s + frames)
            state["peaks"].pop(src.id, None)
            set_status(name + "完成（Ctrl+Z 可復原）"); redraw(); schedule_autosave()
        run_task(name, fn, done)

    def apply_speed(ti, s, e, rate):
        if rate <= 0:
            return
        push_undo()
        def fn(progress):
            return render_speed(project, ti, s, e, rate, state["temp_dir"])
        def done(result):
            src, frames = result
            replace_range_with_source(project, ti, s, e, src, frames)
            project.selection = (ti, s, s + frames)
            set_status("變速完成 %.2fx（Ctrl+Z 可復原）" % rate); redraw(); schedule_autosave()
        run_task("變更速度（不變調）", fn, done)

    # ---- 檔案操作 ----
    def add_track():
        if len(project.tracks) >= 2:
            messagebox.showinfo("cool26", "總軌道數上限為 2 軌。"); return
        push_undo()
        project.tracks.append(Track("第 2 軌（配樂）", height=DOUBLE_TRACK_H))
        for _tr in project.tracks:
            _tr.height = DOUBLE_TRACK_H
        state["track_height_manual"] = False
        fit_track_heights(canvas.winfo_height())
        redraw()

    def open_file():
        path = filedialog.askopenfilename(
            title="開啟音訊檔案", filetypes=[("音訊檔", "*.wav *.mp3"), ("所有檔案", "*.*")])
        if not path:
            return
        ti = project.active_track; pos = project.playhead
        push_undo()
        def fn(progress):
            src = import_audio_file(project, path, state["temp_dir"], progress)
            build_peaks(src.path, state["temp_dir"], progress)
            return src
        def done(src):
            clip = Clip(src.id, 0, src.frames, 0, 1.0, src.name)
            paste_clips(project, ti, pos, [clip])
            project.filename = os.path.splitext(os.path.basename(path))[0]
            project.selection = (ti, pos, pos + src.frames)
            refresh_title(); redraw(); schedule_autosave()
            set_status("已開啟 %s（%s）" % (os.path.basename(path), "Mono" if src.channels == 1 else "Stereo"))
        run_task("開啟檔案", fn, done)

    def handle_drop(event):
        try:
            paths = list(root.tk.splitlist(event.data))
        except Exception:
            paths = [event.data] if event.data else []
        local_y = event.y_root - canvas.winfo_rooty()
        ti = track_at_y(canvas.canvasy(local_y))
        has_clips = bool(ti is not None and project.tracks[ti].clips)
        ok, result = drop_decision(paths, ti, len(project.tracks), has_clips)
        if not ok:
            messagebox.showinfo("cool26", result)
            set_status(result.split("\n")[0])
            return
        path = result
        if not state["temp_dir"]:
            messagebox.showinfo("cool26", "請先選擇暫存資料夾再載入音檔。")
            temp_settings(first_run=True)
            return
        project.active_track = ti
        push_undo()
        def fn(progress):
            src = import_audio_file(project, path, state["temp_dir"], progress)
            build_peaks(src.path, state["temp_dir"], progress)
            return src
        def done(src):
            clip = Clip(src.id, 0, src.frames, 0, 1.0, src.name)
            paste_clips(project, ti, 0, [clip])
            project.filename = os.path.splitext(os.path.basename(path))[0]
            project.selection = (ti, 0, src.frames)
            project.playhead = 0
            refresh_title(); redraw(); schedule_autosave()
            set_status("已拖入第 %d 軌：%s（%s）" % (ti + 1, os.path.basename(path), "Mono" if src.channels == 1 else "Stereo"))
        run_task("載入拖曳音檔", fn, done)
    if dnd_files_type is not None:
        try:
            canvas.drop_target_register(dnd_files_type)
            canvas.dnd_bind("<<Drop>>", handle_drop)
        except Exception:
            pass

    def save_file():
        if project.duration_frames <= 0:
            messagebox.showinfo("cool26", "專案是空的，先錄音或開啟音檔再儲存。"); return
        win = tk.Toplevel(root); win.title("儲存檔案"); win.transient(root); win.grab_set()
        win.configure(bg="#a9acc2")
        fmt_var = tk.StringVar(value="wav")
        bits_var = tk.StringVar(value="Windows PCM（16-bit，預設）")
        tk.Label(win, text="匯出格式（自動混音各音軌）", bg="#a9acc2", font=FONT_B).pack(padx=20, pady=(14, 6), anchor="w")
        tk.Radiobutton(win, text=".wav", variable=fmt_var, value="wav", bg="#a9acc2", font=FONT).pack(anchor="w", padx=30)
        row = tk.Frame(win, bg="#a9acc2"); row.pack(anchor="w", padx=52)
        tk.Label(row, text="編碼：", bg="#a9acc2", font=FONT).pack(side="left")
        bits_box = ttk.Combobox(row, textvariable=bits_var, state="readonly", width=30,
                                values=["Windows PCM（16-bit，預設）",
                                        "Microsoft ADPCM（4-bit 壓縮）"])
        bits_box.pack(side="left")
        tk.Radiobutton(win, text=".mp3（標準音訊格式）", variable=fmt_var, value="mp3",
                       bg="#a9acc2", font=FONT).pack(anchor="w", padx=30, pady=(4, 6))
        chan_var = tk.StringVar(value="stereo")
        chan_row = tk.Frame(win, bg="#a9acc2"); chan_row.pack(anchor="w", padx=30, pady=(0, 10))
        tk.Label(chan_row, text="聲道：", bg="#a9acc2", font=FONT).pack(side="left")
        tk.Radiobutton(chan_row, text="立體聲 (Stereo)", variable=chan_var,
                       value="stereo", bg="#a9acc2", font=FONT).pack(side="left")
        tk.Radiobutton(chan_row, text="單聲道 (Mono)", variable=chan_var,
                       value="mono", bg="#a9acc2", font=FONT).pack(side="left")
        def choose():
            fmt = fmt_var.get(); bits_text = bits_var.get()
            win.destroy()
            path = filedialog.asksaveasfilename(
                title="儲存檔案", defaultextension="." + fmt,
                initialfile=project.filename + "." + fmt,
                filetypes=[(fmt.upper() + " 檔", "*." + fmt)])
            if not path:
                return
            use_adpcm = bits_text.startswith("Microsoft ADPCM")
            out_channels = 1 if chan_var.get() == "mono" else 2
            def fn(progress):
                return export_project(project, path, fmt, 16, False, progress,
                                      adpcm=use_adpcm, channels=out_channels)
            def done(_):
                project.filename = os.path.splitext(os.path.basename(path))[0]
                refresh_title(); set_status("已儲存 " + path)
                messagebox.showinfo("cool26", "儲存完成：\n" + path)
            run_task("儲存檔案（混音匯出）", fn, done)
        tk.Button(win, text="選擇儲存位置…", command=choose, font=FONT_B,
                  bg="#7474f7", fg="#FFFFFF").pack(pady=(0, 14))

    # ---- 編輯操作 ----
    def do_undo():
        snap = history_undo(state["undo"], state["redo"], project.snapshot())
        if snap is None:
            set_status("沒有可復原的步驟"); update_undo_redo_state(); return
        project.restore(snap)
        state["select_anchor"] = None
        refresh_title(); redraw(); schedule_autosave(); update_undo_redo_state()
        set_status("已復原（Ctrl+Y 可重做）")
    def do_redo():
        snap = history_redo(state["undo"], state["redo"], project.snapshot())
        if snap is None:
            set_status("沒有可重做的步驟"); update_undo_redo_state(); return
        project.restore(snap)
        state["select_anchor"] = None
        refresh_title(); redraw(); schedule_autosave(); update_undo_redo_state()
        set_status("已重做（Ctrl+Z 可復原）")
    def do_copy():
        if not project.selection:
            set_status("請先反白選取區間再複製"); return
        ti, s, e = project.selection
        state["clipboard"] = copy_range(project, ti, s, e)
        try:
            meta = write_shared_clipboard(project, ti, s, e)
            state["clipboard_mtime"] = meta["created"]
        except Exception:
            pass
        set_status("已複製 %s（可跨視窗貼上）" % fmt_hms((e - s) / project.sample_rate))
    def do_cut():
        if not project.selection:
            set_status("請先反白選取區間再剪下"); return
        do_copy(); push_undo()
        ti, s, e = project.selection
        delete_range(project, ti, s, e, ripple=True)
        project.playhead = s; project.selection = None
        redraw(); schedule_autosave()
    def _paste_with_clips(clips, mix):
        ti = project.active_track; pos = project.playhead
        total = max(c.timeline_end for c in clips)
        push_undo()
        if not mix:
            paste_clips(project, ti, pos, clips)
            project.selection = (ti, pos, pos + total)
            redraw(); schedule_autosave()
            set_status("已插入貼上 %s（Ctrl+Z 可復原）" % fmt_hms(total / project.sample_rate))
            return
        def fn(progress):
            src, frames = render_effect(project, ti, pos, pos + total,
                                        MixPasteProcessor(project.sources, clips),
                                        state["temp_dir"], "混音貼上")
            build_peaks(src.path, state["temp_dir"], progress)
            return src, frames
        def done(res):
            src, frames = res
            replace_range_with_source(project, ti, pos, pos + total, src, frames)
            project.selection = (ti, pos, pos + total)
            redraw(); schedule_autosave()
            set_status("已混音貼上 %s（Ctrl+Z 可復原）" % fmt_hms(total / project.sample_rate))
        run_task("混音貼上", fn, done)
    def do_paste(mix=False):
        # 其他視窗剛複製的內容優先（共用剪貼簿比本視窗記憶新）
        meta = read_shared_clipboard()
        if meta and (not state["clipboard"]
                     or meta["mtime"] > state.get("clipboard_mtime", 0) + 0.5):
            def fn(progress):
                src = import_audio_file(project, meta["path"], state["temp_dir"], progress)
                build_peaks(src.path, state["temp_dir"], progress)
                return src
            def done(src):
                state["clipboard"] = [Clip(src.id, 0, src.frames, 0, 1.0, src.name)]
                state["clipboard_mtime"] = meta["mtime"]
                _paste_with_clips(state["clipboard"], mix)
            run_task("讀取跨視窗剪貼簿", fn, done)
            return
        if not state["clipboard"]:
            set_status("剪貼簿是空的"); return
        _paste_with_clips(state["clipboard"], mix)
    def do_mix_paste():
        do_paste(mix=True)
    def do_split():
        backup = push_undo()
        if split_at(project, project.active_track, project.playhead):
            set_status("已在 %s 分割" % fmt_hms(project.playhead / project.sample_rate))
        else:
            rollback_push_undo(backup); set_status("定位線不在任何片段中間，無法分割")
        redraw(); schedule_autosave()
    def do_merge():
        ti = project.active_track
        sel = None
        if project.selection and project.selection[0] == ti:
            sel = (project.selection[1], project.selection[2])
        backup = push_undo()
        result = merge_adjacent(project, ti, project.playhead, sel)
        if result is None:
            rollback_push_undo(backup)
            messagebox.showinfo("cool26", "找不到相鄰的兩段音訊可合併。\n請把定位線放在相鄰片段上，或反白涵蓋相鄰兩段。")
            return
        kind, s, e = result
        if kind == "render":
            def fn(progress):
                return render_effect(project, ti, s, e, GainProcessor(1.0), state["temp_dir"], "合併")
            def done(res):
                src, frames = res
                replace_range_with_source(project, ti, s, e, src, frames)
                project.selection = (ti, s, s + frames)
                set_status("已合併（Ctrl+Z 可復原）"); redraw(); schedule_autosave()
            run_task("合併片段", fn, done)
        else:
            project.selection = (ti, s, e)
            set_status("已合併（Ctrl+Z 可復原）"); redraw(); schedule_autosave()
    def do_delete():
        if not project.selection:
            return
        push_undo()
        ti, s, e = project.selection
        delete_range(project, ti, s, e, ripple=True)
        project.playhead = s; project.selection = None
        redraw(); schedule_autosave()
    def add_bookmark():
        push_undo()
        if project.playhead not in project.bookmarks:
            project.bookmarks.append(project.playhead); project.bookmarks.sort()
        set_status("書籤 %s" % fmt_hms(project.playhead / project.sample_rate))
        redraw(); schedule_autosave()
    def bookmark_manager():
        win = tk.Toplevel(root); win.title("書籤管理"); win.transient(root)
        win.configure(bg="#a9acc2")
        listbox = tk.Listbox(win, font=FONT, width=24, height=10)
        listbox.pack(padx=16, pady=10)
        def refresh():
            listbox.delete(0, "end")
            for bm in project.bookmarks:
                listbox.insert("end", fmt_hms(bm / project.sample_rate))
        refresh()
        def jump():
            sel = listbox.curselection()
            if sel:
                project.playhead = project.bookmarks[sel[0]]; redraw()
        def delete():
            sel = listbox.curselection()
            if sel:
                push_undo(); project.bookmarks.pop(sel[0]); refresh(); redraw()
        row = tk.Frame(win, bg="#a9acc2"); row.pack(pady=(0, 12))
        tk.Button(row, text="跳到書籤", command=jump, font=FONT).pack(side="left", padx=4)
        tk.Button(row, text="刪除書籤", command=delete, font=FONT).pack(side="left", padx=4)

    # ---- 播錄 ----
    def sd_module():
        import sounddevice as sd
        return sd

    def play_from(frame):
        stop_playback(reset=False)
        if project.duration_frames <= frame:
            set_status("定位線之後沒有音訊"); return
        try:
            sd = sd_module()
        except Exception as exc:
            messagebox.showerror("cool26", "無法載入音訊裝置模組：\n" + str(exc)); return
        project.playhead = frame
        state["play_start_frame"] = frame
        pos = [frame]
        def callback(outdata, frames, time_info, status):
            block = project.read_mix_range(pos[0], frames)
            outdata[:] = np.clip(block, -1.0, 1.0)
            pos[0] += frames
            project.playhead = min(pos[0], project.duration_frames)
            state["vu_level"] = float(np.max(np.abs(block))) if len(block) else 0.0
            if pos[0] >= project.duration_frames:
                raise sd.CallbackStop()
        try:
            stream = sd.OutputStream(samplerate=project.sample_rate, channels=2,
                                     dtype="float32", device=state["output_device"],
                                     callback=callback, blocksize=2048)
            stream.start()
        except Exception as exc:
            messagebox.showerror("cool26", "無法開始播放（請檢查輸出裝置）：\n" + str(exc)); return
        state["play_stream"] = stream; state["playing"] = True; state["paused"] = False
        set_status("播放中（Space 暫停）")
        ui_tick()

    def stop_playback(reset=True):
        stream = state["play_stream"]
        if stream is not None:
            try:
                stream.stop(); stream.close()
            except Exception:
                pass
            state["play_stream"] = None
        if state["playing"] and reset:
            project.playhead = state["play_start_frame"]
        state["playing"] = False; state["paused"] = False
        set_vu(0.0)

    def toggle_play():
        if state["recording"]:
            return
        if state["playing"] and not state["paused"]:
            toggle_pause(); return
        if state["paused"] and state["play_stream"] is not None:
            state["play_stream"].start(); state["paused"] = False; state["playing"] = True
            set_status("播放中（Space 暫停）"); ui_tick(); return
        play_from(project.playhead)

    def toggle_pause():
        if state["playing"] and state["play_stream"] is not None and not state["paused"]:
            state["play_stream"].stop(); state["paused"] = True
            set_vu(0.0); set_status("已暫停（Space 繼續）"); redraw()

    def stop_all():
        if state["recording"]:
            stop_recording()
        stop_playback(reset=True)
        set_status("已停止"); redraw()

    def ui_tick():
        if state["playing"] and not state["paused"]:
            if state["play_stream"] is not None and not state["play_stream"].active:
                stop_playback(reset=False); redraw(); return
            set_vu(state["vu_level"])
            # 定位線跟隨：超出可見範圍時捲動
            w = canvas.winfo_width()
            if frame_to_x(project.playhead) > w - 40:
                state["view_start"] = max(0, project.playhead - int(2 * project.sample_rate))
                redraw()
            else:
                px = frame_to_x(project.playhead)
                canvas.coords("playhead", px, 0, px, canvas.winfo_height())
                update_time_label()
            root.after(50, ui_tick)
        elif state["recording"]:
            rec = state["rec"]
            set_vu(rec["level"])
            update_time_label()
            redraw()
            root.after(120, ui_tick)

    def start_recording():
        if state["recording"]:
            stop_recording(); return
        if not state["temp_dir"] or not os.path.isdir(state["temp_dir"]):
            # 第一次啟動若把選暫存資料夾的視窗關掉，錄音檔沒地方放。
            # 明確引導先選好，不要按了沒反應。
            messagebox.showinfo(
                "cool26", "錄音前請先選擇暫存資料夾（錄音檔會先存在那裡）。\n"
                          "建議選 D 槽等空間較大的位置，選好後再按一次錄音鍵。")
            temp_settings(first_run=True)
            return
        set_status("準備錄音…")
        stop_playback(reset=False)
        try:
            sd = sd_module()
        except Exception as exc:
            messagebox.showerror("cool26", "無法載入音訊裝置模組：\n" + str(exc)); return
        ti = project.active_track
        push_undo()
        split_at(project, ti, project.playhead)
        later = [c for c in project.tracks[ti].clips if c.timeline_start >= project.playhead]
        later_orig = {id(c): c.timeline_start for c in later}
        try:
            os.makedirs(state["temp_dir"], exist_ok=True)
            path = os.path.join(state["temp_dir"], "rec-%s.wav" % uuid.uuid4().hex[:10])
            writer = WavWriter(path, project.sample_rate, 1, float_fmt=True)
        except Exception as exc:
            messagebox.showerror(
                "cool26", "無法在暫存資料夾建立錄音檔：\n%s\n\n"
                          "請到「選項 → 設定暫存資料夾」換一個位置再試。" % exc)
            set_status("錄音未開始：暫存資料夾無法寫入")
            return
        src = project.add_source(path, project.sample_rate, 0, "錄音", channels=1)
        clip = Clip(src.id, 0, 0, project.playhead, 1.0, "錄音")
        project.tracks[ti].clips.append(clip); project.tracks[ti].sort()
        rec = {"source_id": src.id, "clip": clip, "writer": writer, "path": path,
               "frames": 0, "level": 0.0, "peak_blocks": [], "peak_buf": [],
               "queue": queue.Queue(), "ti": ti, "later": later, "later_orig": later_orig,
               "start": project.playhead}
        state["rec"] = rec
        def writer_thread():
            while True:
                block = rec["queue"].get()
                if block is None:
                    break
                writer.write(block)
        rec["thread"] = threading.Thread(target=writer_thread, daemon=True)
        rec["thread"].start()
        def callback(indata, frames, time_info, status):
            block = process_input_block(indata, state["input_channel_mode"],
                                        state["input_gain_db"])
            rec["queue"].put(block.copy())
            rec["frames"] += frames
            rec["level"] = float(np.max(np.abs(block))) if len(block) else 0.0
            # 即時 peaks
            rec["peak_buf"].append(block)
            total = sum(len(b) for b in rec["peak_buf"])
            while total >= PEAK_BLOCK:
                joined = np.vstack(rec["peak_buf"])
                head, tail = joined[:PEAK_BLOCK], joined[PEAK_BLOCK:]
                rec["peak_blocks"].append((float(head.min()), float(head.max())))
                rec["peak_buf"] = [tail] if len(tail) else []
                total = len(tail)
            clip.src_end = rec["frames"]
            src.frames = rec["frames"]
            for c in later:
                c.timeline_start = later_orig[id(c)] + rec["frames"]
        # 依名稱找回上次選的輸入裝置（介面插拔後索引會變，名稱不會）；
        # 沒接上就跟隨系統預設。WASAPI 裝置加 auto_convert 讓取樣率正確轉換。
        device_index = state["input_device"]
        device_note = ""
        try:
            _devices = sd.query_devices(); _hostapis = sd.query_hostapis()
            _resolved = resolve_saved_device(_devices, _hostapis,
                                             state["input_device_name"],
                                             state["input_device_hostapi"], "input")
            if _resolved is not None:
                device_index = _resolved
            elif state["input_device_name"]:
                device_index = None
                device_note = "（上次的輸入裝置未接上，改用系統預設）"
        except Exception:
            _devices, _hostapis = [], []
        def _open_input(dev):
            channels = 2
            extra = None
            try:
                info = sd.query_devices(dev, "input") if dev is not None else \
                    sd.query_devices(sd.default.device[0], "input")
                channels = max(1, min(2, int(info["max_input_channels"])))
                if "wasapi" in hostapi_name(_devices, _hostapis,
                                            dev if dev is not None
                                            else sd.default.device[0]).lower():
                    extra = sd.WasapiSettings(auto_convert=True)
            except Exception:
                pass
            kwargs = dict(samplerate=project.sample_rate, channels=channels,
                          dtype="float32", device=dev,
                          callback=callback, blocksize=1024)
            if extra is not None:
                kwargs["extra_settings"] = extra
            s = sd.InputStream(**kwargs)
            s.start()
            return s
        try:
            try:
                stream = _open_input(device_index)
            except Exception:
                if device_index is None:
                    raise
                # 選的裝置開不起來（被占用／取樣率不合）→ 退回系統預設再試一次
                device_note = "（選的輸入裝置無法開啟，改用系統預設）"
                stream = _open_input(None)
        except Exception as exc:
            rec["queue"].put(None); writer.close()
            project.tracks[ti].clips.remove(clip)
            state["rec"] = None
            messagebox.showerror("cool26", "無法開始錄音（請檢查麥克風裝置）：\n" + str(exc))
            redraw(); return
        state["rec_stream"] = stream; state["recording"] = True
        _mode_label = dict(INPUT_CHANNEL_MODES)[state["input_channel_mode"]]
        set_status("錄音中（Mono 單聲道）… %s，Input Gain +%.0f dB%s（Ctrl+R 或停止鍵結束）"
                   % (_mode_label, state["input_gain_db"], device_note))
        ui_tick()

    def stop_recording():
        if not state["recording"]:
            return
        rec = state["rec"]
        try:
            state["rec_stream"].stop(); state["rec_stream"].close()
        except Exception:
            pass
        state["rec_stream"] = None; state["recording"] = False
        rec["queue"].put(None); rec["thread"].join(timeout=5)
        rec["writer"].close()
        src = project.sources[rec["source_id"]]
        src.frames = rec["frames"]; src._wav = None
        rec["clip"].src_end = rec["frames"]
        if rec["frames"] == 0:
            project.tracks[rec["ti"]].clips.remove(rec["clip"])
        else:
            project.playhead = rec["start"] + rec["frames"]
            project.selection = (rec["ti"], rec["start"], rec["start"] + rec["frames"])
            ensure_peaks(src)
        state["rec"] = None
        set_vu(0.0); set_status("錄音完成 %s（Mono 單聲道）" % fmt_hms(rec["frames"] / project.sample_rate))
        redraw(); schedule_autosave()

    def zoom(factor):
        center = project.playhead
        state["px_per_sec"] = max(0.05, min(2000.0, state["px_per_sec"] * factor))
        state["view_start"] = max(0, int(center - 300 / state["px_per_sec"] * project.sample_rate))
        redraw()

    # ---- 效果對話框 ----
    def slider_dialog(title, label, lo, hi, default, unit="%", on_ok=None, extra_label=""):
        win = tk.Toplevel(root); win.title(title); win.transient(root); win.grab_set()
        win.configure(bg="#a9acc2")
        if extra_label:
            tk.Label(win, text=extra_label, bg="#a9acc2", font=FONT, justify="left").pack(padx=20, pady=(12, 0), anchor="w")
        tk.Label(win, text=label, bg="#a9acc2", font=FONT_B).pack(padx=20, pady=(10, 4), anchor="w")
        var = tk.DoubleVar(value=default)
        row = tk.Frame(win, bg="#a9acc2"); row.pack(padx=20)
        scale = tk.Scale(row, from_=lo, to=hi, orient="horizontal", length=300,
                         variable=var, bg="#a9acc2", font=FONT_S, resolution=1)
        scale.pack(side="left")
        entry = tk.Entry(row, width=8, font=FONT)
        entry.insert(0, str(int(default))); entry.pack(side="left", padx=6)
        tk.Label(row, text=unit, bg="#a9acc2", font=FONT).pack(side="left")
        def sync_entry(*_):
            entry.delete(0, "end"); entry.insert(0, str(int(var.get())))
        var.trace_add("write", sync_entry)
        def ok():
            try:
                value = float(entry.get())
            except ValueError:
                value = var.get()
            win.destroy(); on_ok(value)
        tk.Button(win, text="執行", command=ok, font=FONT_B, bg="#7474f7", fg="#FFFFFF").pack(pady=14)
        return win

    def effect_gain():
        if not selection_or_clip():
            messagebox.showinfo("cool26", "請先反白選取區間。"); return
        slider_dialog("相對音量調整（Gain %）", "以選區原本音量為 100%，調整至：",
                      0, 300, 100, "%",
                      on_ok=lambda v: apply_processor("相對音量", lambda ti, s, e: GainProcessor(v / 100.0)))

    def effect_normalize():
        target = selection_or_clip()
        if not target:
            messagebox.showinfo("cool26", "請先反白選取區間。"); return
        ti, s, e = target
        set_status("偵測峰值中…")
        def work():
            peak = project.peak_in_range(ti, s, e)
            root.after(0, lambda: show_normalize(ti, s, e, peak))
        threading.Thread(target=work, daemon=True).start()

    def show_normalize(ti, s, e, peak):
        if peak <= 0:
            messagebox.showinfo("cool26", "選區沒有聲音（峰值為 0）。"); return
        suggested = max(1, min(400, int(round(0.95 / peak * 100))))
        extra = "選區最大聲峰值 %.1f%%（作為 100%% 基準）。\n預設值 %d%% 會把峰值拉到約 95%% 滿刻度，避免破音。" % (peak * 100, suggested)
        def on_ok(v):
            factor = min(v / 100.0, 0.99 / peak)
            apply_processor("Normalize", lambda a, b, c: GainProcessor(factor))
        slider_dialog("最大聲基準音量調整（Normalize / Peak %）",
                      "以最大聲基準為 100%，調整至：", 0, 400, suggested, "%",
                      on_ok=on_ok, extra_label=extra)

    def effect_echo():
        if not selection_or_clip():
            messagebox.showinfo("cool26", "請先反白選取區間。"); return
        win = tk.Toplevel(root); win.title("回音"); win.transient(root); win.grab_set()
        win.configure(bg="#a9acc2")
        vars_ = {}
        for label, lo, hi, default, key in [
                ("Ratio（回授比例 %）", 0, 90, 50, "ratio"),
                ("Delay（延遲毫秒）", 10, 2000, 250, "delay"),
                ("Initial Echo Volume（第一次回音音量 %）", 0, 100, 50, "initial")]:
            tk.Label(win, text=label, bg="#a9acc2", font=FONT_B).pack(padx=20, pady=(10, 2), anchor="w")
            var = tk.DoubleVar(value=default); vars_[key] = var
            tk.Scale(win, from_=lo, to=hi, orient="horizontal", length=320, variable=var,
                     bg="#a9acc2", font=FONT_S).pack(padx=20)
        def ok():
            ratio = vars_["ratio"].get() / 100.0
            delay = vars_["delay"].get(); initial = vars_["initial"].get() / 100.0
            win.destroy()
            apply_processor("回音", lambda ti, s, e: EchoProcessor(project.sample_rate, ratio, delay, initial))
        tk.Button(win, text="執行", command=ok, font=FONT_B, bg="#7474f7", fg="#FFFFFF").pack(pady=14)

    def effect_fade(fade_in):
        if not selection_or_clip():
            messagebox.showinfo("cool26", "請先反白選取區間。"); return
        name = "淡入" if fade_in else "淡出"
        slider_dialog(name, name + "比例（佔選區長度）：", 1, 100, 100, "%",
                      on_ok=lambda v: apply_processor(
                          name, lambda ti, s, e: FadeProcessor(e - s, fade_in, v / 100.0)))

    def effect_speed():
        target = selection_or_clip()
        if not target:
            messagebox.showinfo("cool26", "請先反白選取要調速的區間。"); return
        ti, s, e = target
        orig = (e - s) / project.sample_rate
        win = tk.Toplevel(root); win.title("變更速度（變速不變調）"); win.transient(root); win.grab_set()
        win.configure(bg="#a9acc2")
        tk.Label(win, text="反白區間原長度：%s" % fmt_hms(orig), bg="#a9acc2", font=FONT_B).pack(padx=20, pady=(14, 6), anchor="w")
        row = tk.Frame(win, bg="#a9acc2"); row.pack(padx=20, anchor="w")
        tk.Label(row, text="目標長度（時:分:秒）：", bg="#a9acc2", font=FONT).pack(side="left")
        entry = tk.Entry(row, width=12, font=FONT); entry.insert(0, fmt_hms(orig)); entry.pack(side="left")
        tk.Label(win, text="目標較短＝變快，目標較長＝變慢，音高不變。\n也可以直接拖曳片段右下角的 ↔ 把手調速。",
                 bg="#a9acc2", font=FONT_S, justify="left").pack(padx=20, pady=8, anchor="w")
        def ok():
            target_sec = parse_hms(entry.get())
            if not target_sec or target_sec <= 0:
                messagebox.showerror("cool26", "目標長度格式請用 00:00:00。"); return
            rate = orig / target_sec
            win.destroy()
            apply_speed(ti, s, e, rate)
        tk.Button(win, text="執行", command=ok, font=FONT_B, bg="#7474f7", fg="#FFFFFF").pack(pady=(0, 14))

    def effect_denoise():
        win = tk.Toplevel(root); win.title("噪音抑制"); win.transient(root)
        win.configure(bg="#a9acc2"); win.geometry("460x520")
        tk.Label(win, text="噪音抑制（四步驟）", bg="#a9acc2", font=(FONT_FAMILY, 12, "bold")).pack(pady=(12, 4))
        step_label = tk.Label(win, text="", bg="#a9acc2", font=FONT, justify="left", wraplength=420)
        step_label.pack(padx=20, anchor="w")
        def set_step(text):
            step_label.config(text=text)
        set_step("第一步：在音軌上反白一小段「只有噪音、沒有人聲」的樣本，\n然後按下方「取得噪音特徵」。")
        vars_ = {}
        for label, lo, hi, default, key in [
                ("噪音抑制（dB）", 0, 36, 12, "db"),
                ("靈敏度（%）", 10, 300, 100, "sens"),
                ("頻率平滑化（頻帶）", 1, 15, 3, "smooth")]:
            tk.Label(win, text=label, bg="#a9acc2", font=FONT_B).pack(padx=20, pady=(10, 2), anchor="w")
            var = tk.DoubleVar(value=default); vars_[key] = var
            tk.Scale(win, from_=lo, to=hi, orient="horizontal", length=380, variable=var,
                     bg="#a9acc2", font=FONT_S).pack(padx=20)
        def capture():
            if not project.selection:
                messagebox.showinfo("cool26", "請先反白一小段純噪音樣本。"); return
            ti, s, e = project.selection
            set_step("取得噪音特徵中…")
            def work():
                profile = noise_profile_from_blocks(project.iter_track_range(ti, s, e))
                state["denoise"]["profile"] = profile
                root.after(0, lambda: set_step(
                    "第二步完成：已取得噪音特徵。可調整上方三個參數。\n"
                    "第三步：回到音軌反白要降噪的區域。\n第四步：按下方「執行降噪」。"))
            threading.Thread(target=work, daemon=True).start()
        def execute():
            if state["denoise"]["profile"] is None:
                messagebox.showinfo("cool26", "請先完成第一、二步取得噪音特徵。"); return
            if not project.selection:
                messagebox.showinfo("cool26", "第三步：請先反白要降噪的區域。"); return
            profile = state["denoise"]["profile"]
            db = vars_["db"].get(); sens = vars_["sens"].get() / 100.0; smooth = int(vars_["smooth"].get())
            win.destroy()
            apply_processor("噪音抑制", lambda ti, s, e: SpectralGateProcessor(profile, db, sens, smooth))
        row = tk.Frame(win, bg="#a9acc2"); row.pack(pady=16)
        tk.Button(row, text="取得噪音特徵", command=capture, font=FONT_B).pack(side="left", padx=6)
        tk.Button(row, text="執行降噪", command=execute, font=FONT_B,
                  bg="#7474f7", fg="#FFFFFF").pack(side="left", padx=6)

    # ---- 選項 ----
    def show_help():
        win = tk.Toplevel(root); win.title("使用說明 - cool26 " + VERSION); win.transient(root)
        win.geometry("720x640"); win.configure(bg="#a9acc2")
        text = tk.Text(win, font=FONT, wrap="word", bg="#FFFFFF")
        text.insert("1.0", HELP_TEXT); text.config(state="disabled")
        scroll = ttk.Scrollbar(win, command=text.yview); text.config(yscrollcommand=scroll.set)
        text.pack(side="left", fill="both", expand=True, padx=(10, 0), pady=10)
        scroll.pack(side="right", fill="y", pady=10, padx=(0, 10))

    def show_about():
        messagebox.showinfo("About", "cool26\n版本 %s\n\nWindows 桌面錄音剪輯程式\n非破壞性剪輯＋硬碟串流讀取，支援 5 小時長音檔。" % VERSION)

    def temp_settings(first_run=False):
        win = tk.Toplevel(root); win.title("設定暫存資料夾"); win.transient(root)
        if first_run:
            win.grab_set()
        win.configure(bg="#a9acc2")
        tk.Label(win, text="暫存資料夾（錄音、效果渲染、自動儲存、波形快取都放這裡）",
                 bg="#a9acc2", font=FONT_B).pack(padx=20, pady=(14, 4), anchor="w")
        tk.Label(win, text="建議選 D 槽等空間較大的位置，避免擠爆 C 槽。",
                 bg="#a9acc2", font=FONT).pack(padx=20, anchor="w")
        row = tk.Frame(win, bg="#a9acc2"); row.pack(padx=20, pady=10, fill="x")
        entry = tk.Entry(row, font=FONT, width=52)
        entry.insert(0, state["temp_dir"] or default_temp_dir())
        entry.pack(side="left", fill="x", expand=True)
        def browse():
            path = filedialog.askdirectory(title="選擇暫存資料夾")
            if path:
                entry.delete(0, "end"); entry.insert(0, path)
        tk.Button(row, text="瀏覽…", command=browse, font=FONT).pack(side="left", padx=6)
        def clear_old():
            folder = entry.get().strip()
            if not os.path.isdir(folder):
                messagebox.showinfo("cool26", "資料夾不存在。"); return
            cutoff = time.time() - 7 * 86400; removed = 0
            for name in os.listdir(folder):
                p = os.path.join(folder, name)
                try:
                    if os.path.isfile(p) and os.path.getmtime(p) < cutoff and not name.startswith("autosave"):
                        os.remove(p); removed += 1
                except OSError:
                    pass
            peaks_dir = os.path.join(folder, "peaks")
            if os.path.isdir(peaks_dir):
                for name in os.listdir(peaks_dir):
                    p = os.path.join(peaks_dir, name)
                    try:
                        if os.path.getmtime(p) < cutoff:
                            os.remove(p); removed += 1
                    except OSError:
                        pass
            messagebox.showinfo("cool26", "已清除 %d 個超過 7 天的暫存檔。" % removed)
        def ok():
            path = entry.get().strip()
            if not path:
                messagebox.showerror("cool26", "請選擇暫存資料夾。"); return
            try:
                os.makedirs(path, exist_ok=True)
            except Exception as exc:
                messagebox.showerror("cool26", "無法建立資料夾：\n" + str(exc)); return
            state["temp_dir"] = path
            cfg["temp_dir"] = path; save_config(cfg)
            win.destroy()
            if first_run:
                after_first_run()
        row2 = tk.Frame(win, bg="#a9acc2"); row2.pack(pady=(0, 14))
        tk.Button(row2, text="清除過期暫存檔", command=clear_old, font=FONT).pack(side="left", padx=6)
        tk.Button(row2, text="確定", command=ok, font=FONT_B, bg="#7474f7", fg="#FFFFFF").pack(side="left", padx=6)
        return win

    def device_settings():
        try:
            sd = sd_module()
            devices = sd.query_devices()
            try:
                hostapis = sd.query_hostapis()
            except Exception:
                hostapis = []
        except Exception as exc:
            messagebox.showerror("cool26", "無法讀取裝置清單：\n" + str(exc)); return
        win = tk.Toplevel(root); win.title("Device 來源選擇"); win.transient(root); win.grab_set()
        win.configure(bg="#a9acc2")
        # WASAPI 後端優先排前面並標示，切換內建麥克風／外接錄音介面較穩定
        def _options(kind):
            key = "max_input_channels" if kind == "input" else "max_output_channels"
            opts = []
            for i, d in enumerate(devices):
                if d[key] > 0:
                    api = hostapi_name(devices, hostapis, i)
                    label = d["name"] + ("  [%s]" % api if api else "")
                    opts.append((label, i, api))
            return sort_devices_wasapi_first(opts)
        inputs = [("跟隨 Windows 系統預設輸入裝置", None, "")] + _options("input")
        outputs = [("跟隨 Windows 系統預設輸出裝置", None, "")] + _options("output")
        def make_row(label, options, current):
            tk.Label(win, text=label, bg="#a9acc2", font=FONT_B).pack(padx=20, pady=(12, 4), anchor="w")
            var = tk.StringVar()
            names = [o[0] for o in options]
            cur_name = next((o[0] for o in options if o[1] == current), names[0])
            var.set(cur_name)
            box = ttk.Combobox(win, textvariable=var, values=names, state="readonly", width=56)
            box.pack(padx=20)
            return var, options
        in_var, in_opts = make_row("輸入裝置（麥克風）", inputs, state["input_device"])
        # 輸入聲道選擇：單支麥克風插介面單一孔時選 Mono，避免靜音聲道稀釋音量
        tk.Label(win, text="輸入聲道選擇", bg="#a9acc2", font=FONT_B).pack(padx=20, pady=(12, 4), anchor="w")
        mode_var = tk.StringVar(value=dict(INPUT_CHANNEL_MODES)[state["input_channel_mode"]])
        ttk.Combobox(win, textvariable=mode_var, state="readonly", width=56,
                     values=[label for _key, label in INPUT_CHANNEL_MODES]).pack(padx=20)
        tk.Label(win, text="單支麥克風（例如 Scarlett 2i2 只插 Input 1）請選 Mono Input 1，\n"
                           "聲音會置中到左右聲道；Input Gain 滑桿在主畫面 VU 表右邊。",
                 bg="#a9acc2", font=FONT_S, justify="left").pack(padx=20, pady=(6, 0), anchor="w")
        out_var, out_opts = make_row("輸出裝置（喇叭／耳機）", outputs, state["output_device"])
        def ok():
            in_pick = next(o for o in in_opts if o[0] == in_var.get())
            out_pick = next(o for o in out_opts if o[0] == out_var.get())
            state["input_device"], state["output_device"] = in_pick[1], out_pick[1]
            state["input_device_name"] = devices[in_pick[1]]["name"] if in_pick[1] is not None else None
            state["input_device_hostapi"] = in_pick[2] or None
            state["output_device_name"] = devices[out_pick[1]]["name"] if out_pick[1] is not None else None
            state["output_device_hostapi"] = out_pick[2] or None
            state["input_channel_mode"] = next(
                k for k, label in INPUT_CHANNEL_MODES if label == mode_var.get())
            for key in ("input_device", "output_device", "input_device_name",
                        "input_device_hostapi", "output_device_name",
                        "output_device_hostapi", "input_channel_mode"):
                cfg[key] = state[key]
            save_config(cfg); win.destroy()
            set_status("裝置設定已更新：%s" % dict(INPUT_CHANNEL_MODES)[state["input_channel_mode"]])
        tk.Button(win, text="確定", command=ok, font=FONT_B, bg="#7474f7", fg="#FFFFFF").pack(pady=16)

    def set_sample_rate(sr):
        state["sample_rate"] = sr; cfg["sample_rate"] = sr; save_config(cfg)
        if project.duration_frames == 0:
            project.sample_rate = sr
            set_status("取樣率 %d Hz" % sr)
        else:
            messagebox.showinfo("cool26", "取樣率 %d Hz 將於下一個新專案生效。\n（目前專案維持 %d Hz，避免音高改變）" % (sr, project.sample_rate))

    # ---- 選單（第一列）----
    menubar = tk.Menu(root, font=FONT)
    root.config(menu=menubar)
    m_file = tk.Menu(menubar, tearoff=0, font=FONT)
    m_file.add_command(label="新增音訊軌道（上限 2 軌）", command=add_track)
    m_file.add_command(label="開啟電腦音訊檔案… (.wav/.mp3)", command=open_file)
    m_file.add_command(label="儲存檔案…（混音匯出）", command=save_file)
    menubar.add_cascade(label="檔案", menu=m_file)
    m_edit = tk.Menu(menubar, tearoff=0, font=FONT)
    m_edit.add_command(label="復原", accelerator="Ctrl+Z", command=do_undo)
    m_edit.add_command(label="重做", accelerator="Ctrl+Y", command=do_redo)
    state["edit_menu"] = m_edit
    m_edit.add_separator()
    m_edit.add_command(label="複製", accelerator="Ctrl+C", command=do_copy)
    m_edit.add_command(label="剪下", accelerator="Ctrl+X", command=do_cut)
    m_edit.add_command(label="插入貼上", accelerator="Ctrl+V", command=do_paste)
    m_edit.add_command(label="混音貼上", accelerator="Ctrl+Shift+V", command=do_mix_paste)
    m_edit.add_command(label="刪除反白", accelerator="Delete", command=do_delete)
    m_edit.add_separator()
    m_edit.add_command(label="分割", accelerator="Ctrl+K", command=do_split)
    m_edit.add_command(label="合併", accelerator="Ctrl+M", command=do_merge)
    m_edit.add_separator()
    m_edit.add_command(label="書籤（標註定位線）", command=add_bookmark)
    m_edit.add_command(label="書籤管理…", command=bookmark_manager)
    menubar.add_cascade(label="編輯", menu=m_edit)
    m_rec = tk.Menu(menubar, tearoff=0, font=FONT)
    m_rec.add_command(label="錄音", accelerator="Ctrl+R", command=start_recording)
    m_rec.add_command(label="播放", command=toggle_play)
    m_rec.add_command(label="暫停", accelerator="Space", command=toggle_pause)
    m_rec.add_command(label="停止", command=stop_all)
    m_rec.add_separator()
    m_rec.add_command(label="放大時間軸", command=lambda: zoom(1.4))
    m_rec.add_command(label="縮小時間軸", command=lambda: zoom(1 / 1.4))
    menubar.add_cascade(label="播錄", menu=m_rec)
    m_fx = tk.Menu(menubar, tearoff=0, font=FONT)
    m_fx.add_command(label="相對音量調整（Gain %）…", command=effect_gain)
    m_fx.add_command(label="最大聲基準音量調整（Normalize / Peak %）…", command=effect_normalize)
    m_fx.add_command(label="回音…", command=effect_echo)
    m_fx.add_command(label="淡入…", command=lambda: effect_fade(True))
    m_fx.add_command(label="淡出…", command=lambda: effect_fade(False))
    m_fx.add_command(label="變更速度（不變調）…", command=effect_speed)
    m_fx.add_command(label="噪音抑制…", command=effect_denoise)
    menubar.add_cascade(label="效果", menu=m_fx)
    m_opt = tk.Menu(menubar, tearoff=0, font=FONT)
    sr_menu = tk.Menu(m_opt, tearoff=0, font=FONT)
    sr_var = tk.IntVar(value=state["sample_rate"])
    for sr in SAMPLE_RATES:
        sr_menu.add_radiobutton(label="%d Hz%s" % (sr, "（預設）" if sr == 44100 else ""),
                                variable=sr_var, value=sr,
                                command=lambda s=sr: set_sample_rate(s))
    m_opt.add_cascade(label="取樣率", menu=sr_menu)
    m_opt.add_command(label="Device 來源選擇…", command=device_settings)
    m_opt.add_command(label="設定暫存資料夾…", command=lambda: temp_settings(False))
    m_opt.add_separator()
    m_opt.add_command(label="使用說明與功能說明", command=show_help)
    m_opt.add_command(label="About", command=show_about)
    menubar.add_cascade(label="選項", menu=m_opt)

    # ---- 圖示工具列（第二列）----
    icon_items = []
    def icon_button(parent, symbol, label, color, command, tip=None):
        btn = tk.Button(parent, text=symbol + "\n" + label, command=command,
                        font=(FONT_FAMILY, 9, "bold"), fg=color, bg="#ECEEF5",
                        activebackground="#FFFFFF", activeforeground=color,
                        relief="flat", bd=0, highlightthickness=1,
                        highlightbackground="#C9CCE0", highlightcolor="#C9CCE0",
                        padx=5, pady=3, cursor="hand2")
        btn.bind("<Enter>", lambda e: (btn.config(bg="#FFFFFF"),
                                        set_status(tip) if tip else None))
        btn.bind("<Leave>", lambda e: btn.config(bg="#ECEEF5"))
        btn._symbol, btn._label = symbol, label
        icon_items.append(btn)
        return btn
    def icon_separator(parent):
        sep = tk.Frame(parent, width=2, bg="#8E92B4")
        icon_items.append(sep)
        return sep
    def layout_icons(event=None):
        # 寬視窗一列排完；窄視窗（迷你尺寸）自動換行，不裁掉圖示
        width = icon_bar.winfo_width()
        if width <= 1:
            width = 960
        cols = len(icon_items) if width >= 900 else max(5, (width - 12) // 48)
        for i, item in enumerate(icon_items):
            item.grid(row=i // cols, column=i % cols, sticky="nsew", padx=1, pady=1)
    icon_bar.bind("<Configure>", layout_icons)
    icon_button(icon_bar, "＋", "新增軌", "#2E6BE6", add_track)
    icon_button(icon_bar, "📂", "開啟", "#2E6BE6", open_file)
    icon_button(icon_bar, "💾", "儲存", "#2E6BE6", save_file)
    icon_separator(icon_bar)
    state["undo_btn"] = icon_button(icon_bar, "↩", "復原", "#334155", do_undo)
    state["redo_btn"] = icon_button(icon_bar, "↪", "重做", "#334155", do_redo)
    icon_button(icon_bar, "⧉", "複製", "#334155", do_copy)
    icon_button(icon_bar, "✂", "剪下", "#334155", do_cut)
    icon_button(icon_bar, "📋", "插入貼上", "#334155", do_paste,
                tip="插入貼上 (Ctrl+V)")
    icon_button(icon_bar, "➕", "混音貼上", "#334155", do_mix_paste,
                tip="混音貼上 (Ctrl+Shift+V)")
    icon_button(icon_bar, "✂", "分割", "#334155", do_split)
    icon_button(icon_bar, "⛓", "合併", "#334155", do_merge)
    icon_button(icon_bar, "🔖", "書籤", "#F43F5E", add_bookmark)
    icon_separator(icon_bar)
    icon_button(icon_bar, "🔊", "音量", "#8B5CF6", effect_gain)
    icon_button(icon_bar, "📈", "Normalize", "#8B5CF6", effect_normalize)
    icon_button(icon_bar, "〰", "回音", "#8B5CF6", effect_echo)
    icon_button(icon_bar, "◢", "淡入", "#8B5CF6", lambda: effect_fade(True))
    icon_button(icon_bar, "◣", "淡出", "#8B5CF6", lambda: effect_fade(False))
    icon_button(icon_bar, "⏩", "變速", "#8B5CF6", effect_speed)
    icon_button(icon_bar, "🔇", "降噪", "#8B5CF6", effect_denoise)
    layout_icons()
    _compact = [None]
    def apply_compact(event=None):
        w, h = root.winfo_width(), root.winfo_height()
        if w <= 1 or h <= 1:
            return
        compact = h < 400
        layout_icons()
        if _compact[0] == compact:
            # 寬度變化仍要處理時間標籤顯示
            if w < 700:
                time_label.pack_forget()
            elif not time_label.winfo_ismapped():
                time_label.pack(side="right", padx=8)
            return
        _compact[0] = compact
        for item in icon_items:
            if hasattr(item, "_symbol"):
                item.config(text=item._symbol if compact else item._symbol + "\n" + item._label,
                            font=(FONT_FAMILY, 11, "bold") if compact
                            else (FONT_FAMILY, 9, "bold"),
                            pady=1 if compact else 3)
        for btn in transport_buttons:
            btn.config(font=(FONT_FAMILY, 12, "bold") if compact
                       else (FONT_FAMILY, 16, "bold"),
                       padx=6 if compact else 10)
        vu_canvas.config(height=14 if compact else 22)
        title_bar.config(height=26 if compact else 34)
        if w < 700:
            time_label.pack_forget()
        elif not time_label.winfo_ismapped():
            time_label.pack(side="right", padx=8)
        layout_icons()
    root.bind("<Configure>", apply_compact)

    # ---- 播錄列（第四列左）----
    transport_buttons = []
    def transport_button(symbol, color, command, tip):
        btn = tk.Button(transport, text=symbol, command=command,
                        font=(FONT_FAMILY, 16, "bold"), fg=color, bg="#a9acc2",
                        activebackground="#EDE9FF", relief="flat", bd=0, padx=10, cursor="hand2")
        btn.pack(side="left", padx=2)
        btn.bind("<Enter>", lambda e: (btn.config(bg="#F2F0FF"), set_status(tip)))
        btn.bind("<Leave>", lambda e: btn.config(bg="#a9acc2"))
        transport_buttons.append(btn)
        return btn
    transport_button("●", "#E74C3C", start_recording, "錄音 Ctrl+R")
    transport_button("▶", "#27AE60", toggle_play, "播放")
    transport_button("❚❚", "#5A6270", toggle_pause, "暫停 Space")
    transport_button("■", "#5A6270", stop_all, "停止")
    transport_button("＋", "#5A6270", lambda: zoom(1.4), "放大時間軸（或滾輪往上）")
    transport_button("－", "#5A6270", lambda: zoom(1 / 1.4), "縮小時間軸（或滾輪往下）")

    # ---- 快捷鍵 ----
    def bind_key(seq, fn):
        root.bind_all(seq, lambda e: (fn(), "break")[1])
        if IS_MAC and "Control" in seq:
            # macOS 快捷鍵自動對應 Cmd（Command），功能與 Windows Ctrl 相同
            root.bind_all(seq.replace("Control", "Command"),
                          lambda e: (fn(), "break")[1])
    bind_key("<Control-z>", do_undo)
    bind_key("<Control-y>", do_redo); bind_key("<Control-Y>", do_redo)
    bind_key("<Control-Shift-z>", do_redo); bind_key("<Control-Shift-Z>", do_redo)
    update_undo_redo_state()
    bind_key("<Control-c>", do_copy); bind_key("<Control-x>", do_cut)
    bind_key("<Control-v>", do_paste)
    bind_key("<Control-Shift-v>", do_mix_paste); bind_key("<Control-Shift-V>", do_mix_paste)
    bind_key("<Control-k>", do_split)
    bind_key("<Control-m>", do_merge); bind_key("<Control-r>", start_recording)
    bind_key("<Delete>", do_delete)
    def space_key(event):
        if isinstance(event.widget, (tk.Entry, tk.Text)):
            return
        if state["playing"] and not state["paused"]:
            toggle_pause()
        else:
            toggle_play()
        return "break"
    root.bind_all("<space>", space_key)

    # ---- 啟動流程 ----
    def track_choice():
        win = tk.Toplevel(root); win.title("cool26 新專案"); win.transient(root); win.grab_set()
        win.configure(bg="#a9acc2")
        tk.Label(win, text="請選擇軌道數量", bg="#a9acc2",
                 font=(FONT_FAMILY, 13, "bold")).pack(padx=30, pady=(18, 10))
        def choose(n):
            nonlocal project
            project = Project(state["sample_rate"], n)
            win.destroy(); refresh_title(); redraw()
            set_status("新專案：%s" % ("單軌（純人聲錄音）" if n == 1 else "雙軌（人聲＋配樂剪輯）"))
        tk.Button(win, text="單軌（1 軌，純人聲錄音）", command=lambda: choose(1),
                  font=FONT_B, bg="#FFFFFF", width=34, pady=8).pack(padx=30, pady=5)
        tk.Button(win, text="雙軌（2 軌，人聲＋配樂剪輯）", command=lambda: choose(2),
                  font=FONT_B, bg="#FFFFFF", width=34, pady=8).pack(padx=30, pady=5)
        tk.Label(win, text="進入後仍可透過「檔案 → 新增音訊軌道」增加至上限 2 軌。",
                 bg="#a9acc2", font=FONT_S).pack(pady=(6, 16))

    def after_first_run():
        p = latest_autosave_path()
        restored = False
        if p and os.path.exists(p) and os.path.getsize(p) > 10:
            try:
                with open(p, "r", encoding="utf-8") as f:
                    data = json.load(f)
                has_clips = any(t.get("clips") for t in data.get("tracks", []))
            except Exception:
                has_clips = False
            if has_clips and messagebox.askyesno(
                    "cool26", "偵測到上次自動儲存的編輯進度，要還原嗎？\n（選「否」將開啟新專案）"):
                nonlocal_project_restore(data)
                restored = True
        if not restored:
            track_choice()

    def nonlocal_project_restore(data):
        nonlocal project
        project = Project.from_json(data)
        refresh_title(); redraw()
        set_status("已還原上次進度")

    def on_close():
        do_autosave()
        stop_playback(reset=False)
        if state["recording"]:
            stop_recording()
        root.destroy()
    root.protocol("WM_DELETE_WINDOW", on_close)

    refresh_title()
    draw_vu_base(); set_vu(0.0)
    redraw()
    root.after(60000, autosave_tick)
    if test_mode:
        for arg in argv:
            if os.path.exists(arg):
                src = import_audio_file(project, arg, state["temp_dir"])
                project.tracks[0].clips.append(Clip(src.id, 0, src.frames, 0, 1.0, src.name))
                project.filename = os.path.splitext(os.path.basename(arg))[0]
                project.selection = (0, project.sample_rate, project.sample_rate * 3)
                project.bookmarks = [project.sample_rate * 2]
                refresh_title(); ensure_peaks(src)
                break
        root.after(800, redraw)
    elif not state["temp_dir"]:
        root.after(200, lambda: temp_settings(first_run=True))
    else:
        os.makedirs(state["temp_dir"], exist_ok=True)
        root.after(200, after_first_run)
    root.mainloop()

if __name__ == "__main__":
    if np is None:
        print("cool26 需要 numpy")
        sys.exit(1)
    run_gui(sys.argv[1:])
