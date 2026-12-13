"""Build the pinned Lean library, audit coverage and optionally replay its modules."""
import argparse
import concurrent.futures
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
LIB = "XyeorexaFormalization"
os.chdir(ROOT)
os.environ.setdefault("LEAN_NUM_THREADS", "4")
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--volume", action="store_true",
                    help="only build and audit the Theorem 2 import closure")
parser.add_argument("--replay", action="store_true",
                    help="replay each mathematical module in a separate Lean kernel process")
parser.add_argument("--jobs", type=int, choices=(1, 2), default=1,
                    help="maximum simultaneous replay processes")
args = parser.parse_args()


def run(argv, **kw):
    result = subprocess.run(argv, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, **kw)
    if result.returncode:
        sys.exit(f"{argv!r} exited with {result.returncode}\n{result.stdout}")
    return result.stdout


library = [Path(LIB + ".lean"), *sorted(Path(LIB).rglob("*.lean"))]
drivers = [Path("Volume.lean")]
targets = []
if args.volume:
    # Discover the closure from the independent driver, without reading Phase II.
    library = []
    pending = drivers.copy()
    while pending:
        path = pending.pop()
        for name in re.findall(r"^import (XyeorexaFormalization\.\S+)", path.read_text(), re.M):
            if path in drivers:
                targets.append(name)
            dep = Path(*name.split(".")).with_suffix(".lean")
            if dep not in library:
                library.append(dep)
                pending.append(dep)
    if not targets:
        sys.exit("No volume targets found.")
else:
    drivers.extend([Path("Main.lean"), Path("Comparator.lean")])
tracked = [*library, *drivers, Path("lake-manifest.json"),
           Path("lakefile.toml"), Path("lean-toolchain"), Path("scripts/verify.py")]


def snapshot():
    return {str(f): hashlib.sha256(f.read_bytes()).hexdigest() for f in tracked}


initial = snapshot()
for path in [*library, *drivers]:
    # Supplementary text guard. The environment audit in Main.lean is decisive.
    bad = re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b",
                    path.read_text())
    if bad:
        sys.exit(f"Review {bad.group()} in {path}")
print(run(["lean", "--version"]).strip(), flush=True)
print("Checking the library with Lake", flush=True)
subprocess.run(["lake", "build", *targets], check=True)
out = run(["lake", "env", "lean", "Volume.lean"])
print(out, end="", flush=True)
if "VOLUME AUDIT PASSED" not in out:
    sys.exit("Standalone volume audit missing.")
observed = set(re.findall(r"^Volume module (\S+)$", out, re.M))
if not args.volume:
    print(run(["lake", "env", "lean", "Comparator.lean"]), end="")
    print("Comparator.lean passed")
    out = run(["lake", "env", "lean", "Main.lean"])
    print(out, end="", flush=True)
    if "THEOREM 2 DEPENDENCY CHECK PASSED" not in out or "AXIOM AUDIT PASSED" not in out:
        sys.exit("Full dependency check missing.")
    observed = set(re.findall(r"^Auditing module (\S+)$", out, re.M))
expected = {".".join(p.with_suffix("").parts) for p in library}
if observed != expected:
    sys.exit(f"Module coverage mismatch. Missing {expected-observed}, extra {observed-expected}")
if args.replay:
    # The library root is only an import list. Check this before excluding it.
    if not args.volume and any(s.strip() and not s.startswith("import ") for s in library[0].read_text().splitlines()):
        sys.exit("Library root changed. Check it before replay.")
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    env["LEAN_PATH"] = run(["lake", "env", "printenv", "LEAN_PATH"]).strip()

    def check(module):
        result = run(["leanchecker", "--verbose", module], env=env)
        if f"replaying {module}" not in result.splitlines():
            raise RuntimeError(f"No replay record for {module}\n{result}")
        return f"Kernel replay passed for {module}"

    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for message in pool.map(check, sorted(expected - {LIB})):
            print(message, flush=True)
    print(f"REPLAY PASSED for {len(expected - {LIB})} mathematical modules")
if initial != snapshot() or (not args.volume and set(library[1:]) != set(Path(LIB).rglob("*.lean"))):
    sys.exit("Sources changed during verification. Please rerun.")
print("Verified source hashes (SHA-256)")
for f, digest in sorted(initial.items()):
    print(f"{digest}  {f}")
