"""Check the repository distribution and its archived proof input hashes. No Lean needed."""
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
MAIN, REVIEW = "verification/SHA256SUMS", "review/SHA256SUMS"
ROW = re.compile(r"([0-9a-f]{64})  (.+)")


def check(name, digest):
    path = ROOT / name
    if Path(name).is_absolute() or ".." in Path(name).parts:
        sys.exit(f"Invalid inventory path: {name}")
    if not path.is_file() or path.resolve() != path:
        sys.exit(f"Missing or indirect inventory path: {name}")
    if sha256(path.read_bytes()).hexdigest() != digest:
        sys.exit(f"Digest mismatch: {name}")


def records(filename, log=False):
    result = {}
    for line in (ROOT / filename).read_text(encoding="utf-8").splitlines():
        row = ROW.fullmatch(line)
        if not row:
            if log:
                continue
            sys.exit(f"Bad entry in {filename}: {line!r}")
        digest, name = row.groups()
        if name in result or Path(name).as_posix() != name:
            sys.exit(f"Repeated or noncanonical path in {filename}: {name}")
        check(name, digest)
        result[name] = digest
    return result


def main():
    primary = records(MAIN)
    if REVIEW not in primary or MAIN in primary:
        sys.exit("The primary inventory must include the review inventory and omit itself.")
    review = records(REVIEW)
    if (any(n.startswith("review/") and n != REVIEW for n in primary)
            or any(not n.startswith("review/") or n == REVIEW for n in review)):
        sys.exit("Unexpected division of files between the two inventories.")
    files = set(primary) | set(review) | {MAIN}
    if (ROOT / ".git").exists():
        raw = subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT)
        tracked = set(raw.decode("utf-8").split("\0")[:-1])
        if tracked != files:
            sys.exit(f"Tracked file / inventory difference: {sorted(tracked ^ files)}")
        print(f"Git index covers the same {len(files)} paths.")
    print(f"SHA-256 verified for {len(primary)} main and {len(review)} review entries.")
    phase = records("verification/phase-ii.log", log=True)
    volume = records("verification/volume.log", log=True)
    if (len(phase) != 120 or len(volume) != 35 or not volume.items() <= phase.items()
            or not set(phase) <= files):
        sys.exit("Unexpected Phase II or standalone input coverage.")
    spec = "independent-audit/independent-lean/IndependentSpec.lean"
    audit = (ROOT / "verification/opus-replay.log").read_text(encoding="utf-8")
    if f"{primary[spec]} IndependentSpec.lean" not in audit.splitlines():
        sys.exit("Audit statement source differs from the recorded replay.")
    print("Matched 120 Phase II inputs, the 35-input volume subset and the audit specification.")
    print("This checks file integrity. Run the proof replay separately.")


if __name__ == "__main__":
    main()
