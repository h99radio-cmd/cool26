# -*- mode: python ; coding: utf-8 -*-
"""cool26 macOS 打包設定（PyInstaller）。

在 macOS 上執行：  pyinstaller cool26-mac.spec
產出：dist/cool26.app（再用 hdiutil 做成 .dmg，見 build-mac.yml）
Apple Silicon（M1/M2/M3/M4）與 Intel 需分別在對應晶片的機器上打包，
GitHub Actions workflow 已用 matrix 同時產出兩種版本。
"""
from PyInstaller.utils.hooks import collect_data_files, collect_dynamic_libs

datas = []
binaries = []
# tkinterdnd2 的 tkdnd 原生函式庫（拖放匯入用）
datas += collect_data_files("tkinterdnd2")
binaries += collect_dynamic_libs("tkinterdnd2")
# sounddevice 內含 PortAudio、miniaudio / lameenc 為原生擴充，PyInstaller 會自動收集

a = Analysis(
    ["cool26.py"],
    pathex=[],
    binaries=binaries,
    datas=datas,
    hiddenimports=["sounddevice", "miniaudio", "lameenc", "tkinterdnd2"],
    hookspath=[],
    hooksconfig={},
    runtime_hooks=[],
    excludes=[],
    noarchive=False,
)
pyz = PYZ(a.pure)

exe = EXE(
    pyz,
    a.scripts,
    [],
    exclude_binaries=True,
    name="cool26",
    debug=False,
    bootloader_ignore_signals=False,
    strip=False,
    upx=False,
    console=False,          # 視窗程式，不開終端機
    disable_windowed_traceback=False,
    argv_emulation=False,
    target_arch=None,       # 依打包機器晶片：arm64 或 x86_64
    codesign_identity=None, # 未簽名（學員第一次開啟需右鍵→打開）
    entitlements_file=None,
)
coll = COLLECT(
    exe,
    a.binaries,
    a.datas,
    strip=False,
    upx=False,
    upx_exclude=[],
    name="cool26",
)
app = BUNDLE(
    coll,
    name="cool26.app",
    icon=None,
    bundle_identifier="tw.cool26.app",
    info_plist={
        "CFBundleName": "cool26",
        "CFBundleDisplayName": "cool26",
        "CFBundleShortVersionString": "1.16",
        "CFBundleVersion": "1.16",
        # 麥克風權限宣告：沒有這行，按錄音會閃退或沒聲音
        "NSMicrophoneUsageDescription": "cool26 需要存取麥克風以進行錄音",
        "NSHighResolutionCapable": True,
    },
)
