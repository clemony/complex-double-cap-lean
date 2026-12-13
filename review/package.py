"""Build a deterministic private review archive from the two pinned local commits."""
from hashlib import sha256
from io import BytesIO
from pathlib import Path
import argparse
import re
import subprocess
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
PROOF = "0354011b89200cdd1c90bb1fe3227a9b18cd484b"
AUDIT = "f77a80e7539b72e5f5222e774f5871e8af8cb44b"
TOP = "complex-double-cap-lean/"


def snapshot(rev, *paths):
    raw = subprocess.check_output(["git", "archive", "--format=zip", rev, *paths], cwd=ROOT)
    with ZipFile(BytesIO(raw)) as archive:
        if archive.comment.decode() != rev:
            raise ValueError("Git archive revision mismatch")
        return {n: archive.read(n) for n in archive.namelist() if not n.endswith("/")}


def inventory(data):
    return "".join(f"{sha256(data[n]).hexdigest()}  {n}\n" for n in sorted(data)).encode()


def sources():
    proof = snapshot(PROOF)
    previous = proof.pop("verification/SHA256SUMS")
    if sorted(inventory(proof).splitlines()) != sorted(previous.splitlines()):
        raise ValueError("Pinned Phase II inventory mismatch")
    # Keep the original inventory alongside the one used by the extracted tree.
    flow = "XyeorexaFormalization/HermitianFlow.lean"
    annotated = (ROOT / flow).read_bytes()
    new = sha256(annotated).hexdigest()
    if (new != "3bc924e55b9ef849b25ee30d8213f3bd308391fed5bb75470c8f85362a977760"
            or annotated.split(b"\n", 3)[-1] != proof[flow]):
        raise ValueError("Expected only the verified three-line LeanShadow notice")
    old = sha256(proof[flow]).hexdigest()
    proof[flow] = annotated
    current = previous.replace(f"{old}  {flow}".encode(), f"{new}  {flow}".encode())
    if sorted(current.splitlines()) != sorted(inventory(proof).splitlines()):
        raise ValueError("Annotated proof inventory mismatch")
    proof["verification/SHA256SUMS"] = current
    proof["verification/phase-ii-original.sha256"] = previous
    replay = "verification/attribution-replay.txt"
    proof[replay] = (ROOT / replay).read_bytes()
    extra = snapshot(AUDIT, "independent-audit", "verification/opus-replay.log")
    if set(proof) & set(extra):
        raise ValueError("Supplement would change a proof file")
    for name in ("AUDIT_REPORT.md", "INITIAL_FINDINGS.md"):
        key = "independent-audit/" + name
        extra[key], count = re.subn(rb"https://github.com/[^/\s]+/XyeorexaFormalization\b",
                                    b"[private repository URL withheld]", extra[key])
        if count != 1:
            raise ValueError("Unexpected repository reference count")
    return {"Source/" + n: b for n, b in {**proof, **extra}.items()}


def write_zip(data, path):
    forbidden = re.compile(rb"(?i)(/users/|/home/|/private/var/|github_pat_|ghp_[a-z0-9]{32}|"
                           rb"BEGIN [A-Z ]*PRIVATE KEY|github\.com/[^/\s]+/(?:XyeorexaFormalization|complex-double-cap-lean)\b)")
    if any(forbidden.search(body) for body in data.values()):
        raise ValueError("Review archive contents before distribution")
    data["SHA256SUMS"] = inventory(data)
    with ZipFile(path, "x", compression=ZIP_DEFLATED) as archive:
        for name, body in sorted(data.items()):
            info = ZipInfo(TOP + name, date_time=(2026, 12, 13, 0, 0, 0))
            info.compress_type = ZIP_DEFLATED
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            archive.writestr(info, body)
    with ZipFile(path) as archive:
        if archive.testzip() or any(archive.read(TOP + n) != body for n, body in data.items()):
            raise ValueError("ZIP validation failed")
    print(len(data), "files", sha256(path.read_bytes()).hexdigest(), path.name)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--source-only", action="store_true")
    parser.add_argument("--manuscript", type=Path, help="Unmodified Zenodo record 25132741 PDF")
    parser.add_argument("--audit", type=Path, default=ROOT.parent / "audit",
                        help="Original audit directory with the 17 inputs and the report under pdf/")
    args = parser.parse_args()
    data = sources()
    for name in ("LICENSE", "NOTICE", "LICENSING.md"):
        body = (ROOT / name).read_bytes()
        if name == "LICENSING.md":
            body = body.replace(b"](third_party/LeanShadow/", b"](Source/third_party/LeanShadow/")
        data[name] = body
    if not args.source_only:
        fonts = "third_party/DejaVu/LICENSE"
        data[fonts] = (ROOT / fonts).read_bytes()
        for name in ("START_HERE.md", "INTRODUCTION.md", "REVIEW_GUIDE.md", "PROVENANCE.md",
                     "complex-double-cap-lean-review.pdf", "REPLAY.txt"):
            body = (HERE / name).read_bytes()
            if name.endswith(".md"):
                # Move links from the repository review/ directory to the ZIP root.
                # Licensing files sit beside the review notes, outside the pinned tree.
                for item in ("LICENSE", "LICENSING.md", "NOTICE", fonts):
                    for sep in (")", "#"):
                        body = body.replace(f"](../{item}{sep}".encode(), f"]({item}{sep}".encode())
                body = body.replace(b"](../", b"](Source/")
            data[name] = body
        if not args.manuscript:
            parser.error("Provide --manuscript for the complete review archive")
        original = args.manuscript.read_bytes()
        if sha256(original).hexdigest() != "89a721c754b805c9ed49e6c0ec1012e5b45efed365beea0524ce7047e4a57e04":
            raise ValueError("Expected the exact Zenodo manuscript")
        data["Reference/Xyeorexa.pdf"] = original
        report = (args.audit / "pdf" / "Xyeorexa-audit.pdf").read_bytes()
        if sha256(report).hexdigest() != "16d2ebad73be2a535408d5e985e3b33dd83f47da2247d3773571e3f03d8d799f":
            raise ValueError("Expected the archived informal audit report")
        data["audit/pdf/Xyeorexa-audit.pdf"] = report
        records = data["Source/verification/original-audit.sha256"].decode().splitlines()
        for line in records:
            digest, name = line.split("  ", 1)
            rel = Path(name).relative_to("../audit")
            if ".." in rel.parts or rel.is_absolute():
                raise ValueError(name)
            body = (args.audit / rel).read_bytes()
            if sha256(body).hexdigest() != digest:
                raise ValueError("Historical audit input changed " + name)
            data["audit/" + rel.as_posix()] = body
    write_zip(data, args.output)
