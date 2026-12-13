"""Check the repository distribution and its archived proof input hashes. No Lean needed."""
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
MAIN, REVIEW = "verification/SHA256SUMS", "review/SHA256SUMS"
ROW = re.compile(r"([0-9a-f]{64})  (.+)")
FLOW = "XyeorexaFormalization/HermitianFlow.lean"
ORIGINAL = "f0c8e71800bc8ecf795d9ead509e2d66d3c5212193310851384e30ff9a61db50"
ANNOTATED = "3bc924e55b9ef849b25ee30d8213f3bd308391fed5bb75470c8f85362a977760"


def check(name, digest, *, phase_ii=False):
    path = ROOT / name
    if Path(name).is_absolute() or ".." in Path(name).parts:
        sys.exit(f"Invalid inventory path: {name}")
    if not path.is_file() or path.resolve() != path:
        sys.exit(f"Missing or indirect inventory path: {name}")
    data = path.read_bytes()
    if phase_ii and name == FLOW:
        # Pin the complete annotated file before comparing its body to the archived input.
        if digest != ORIGINAL or sha256(data).hexdigest() != ANNOTATED:
            sys.exit(f"Unexpected attribution revision: {name}")
        data = data.split(b"\n", 3)[-1]
    if sha256(data).hexdigest() != digest:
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
        check(name, digest, phase_ii=filename == "verification/phase-ii.log")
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
            or not set(phase) <= files or phase.get(FLOW) != ORIGINAL or FLOW in volume):
        sys.exit("Unexpected Phase II or standalone input coverage.")
    rows = "".join(f"{primary[n]}  {n}\n" for n in sorted(phase))
    replay = (ROOT / "verification/attribution-replay.txt").read_text(encoding="utf-8")
    if sha256(rows.encode("utf-8")).hexdigest() not in replay.split():
        sys.exit("The 120 current input hashes differ from the annotated replay record.")
    spec = "independent-audit/independent-lean/IndependentSpec.lean"
    audit = (ROOT / "verification/opus-replay.log").read_text(encoding="utf-8")
    if f"{primary[spec]} IndependentSpec.lean" not in audit.splitlines():
        sys.exit("Audit statement source differs from the recorded replay.")
    print("Matched 119 unchanged Phase II inputs and the exact annotated HermitianFlow file.")
    print("The body after its three-line notice, all 35 volume inputs and the audit specification match.")
    print("This checks file integrity. Run the proof replay separately.")


if __name__ == "__main__":
    main()
