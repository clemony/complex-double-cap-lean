"""Assemble a minimal Theorem 2 source package from the immutable verification manifest."""
import hashlib
from pathlib import Path
import re
import sys
from zipfile import ZipFile, ZIP_DEFLATED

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
for name in ("verification/volume.log", "verification/volume-nanoda.log", "scripts/nanoda.py",
             "third_party/LeanShadow/LICENSE", "third_party/LeanShadow/README.md",
             "third_party/LeanShadow/UPSTREAM.sha256", ".gitignore"):
    files[name] = (root / name).read_bytes()
files["README.md"] = (root / "VOLUME.md").read_bytes()
imports = [line for line in files["Volume.lean"].decode().splitlines()
           if line.startswith("import XyeorexaFormalization.")]
files["XyeorexaFormalization.lean"] = ("\n".join(imports) + "\n").encode()
with ZipFile(sys.argv[1], "x", compression=ZIP_DEFLATED) as archive:
    for name in sorted(files):
        archive.writestr("complex-double-cap-lean-volume/" + name, files[name])
print(f"Packaged {len(files)} files in {sys.argv[1]}")
