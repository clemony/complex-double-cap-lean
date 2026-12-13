"""Assemble a minimal Theorem 2 source package from the immutable verification manifest."""
import hashlib
from pathlib import Path
import re
import sys
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

root = Path(__file__).resolve().parents[1]
if len(sys.argv) != 2:
    sys.exit("Use python3 scripts/package_volume.py OUTPUT.zip")
files = {}
for sha, name in re.findall(r"^([0-9a-f]{64})  (.+)$",
                            (root / "verification/volume.log").read_text(), re.M):
    if Path(name).is_absolute() or ".." in Path(name).parts or name in files:
        sys.exit(f"Invalid manifest entry {name}")
    data = (root / name).read_bytes()
    if hashlib.sha256(data).hexdigest() != sha:
        sys.exit(f"Changed since standalone verification: {name}")
    files[name] = data
if len(files) != 35:
    sys.exit("Expected 30 modules, Volume.lean and four build inputs.")
for name in ("LICENSE", "NOTICE", "LICENSING.md", "CITATION.cff",
             "verification/volume.log", "verification/volume-nanoda.log", "scripts/nanoda.py",
             "third_party/LeanShadow/LICENSE", "third_party/LeanShadow/README.md",
             "third_party/LeanShadow/UPSTREAM.sha256", ".gitignore"):
    files[name] = (root / name).read_bytes()
files["README.md"] = (root / "VOLUME.md").read_bytes()
imports = [line for line in files["Volume.lean"].decode().splitlines()
           if line.startswith("import XyeorexaFormalization.")]
files["XyeorexaFormalization.lean"] = ("\n".join(imports) + "\n").encode()
files["SHA256SUMS"] = "".join(
    f"{hashlib.sha256(files[name]).hexdigest()}  {name}\n" for name in sorted(files)
).encode()
with ZipFile(sys.argv[1], "x") as archive:
    for name in sorted(files):
        info = ZipInfo("complex-double-cap-lean-volume/" + name, (2026, 12, 13, 0, 0, 0))
        info.compress_type = ZIP_DEFLATED
        info.create_system = 3
        info.external_attr = 0o100644 << 16
        archive.writestr(info, files[name])
print(f"Packaged {len(files)} files in {sys.argv[1]}")
