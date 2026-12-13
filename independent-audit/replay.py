"""Recheck the archived Opus comparisons against this checkout. Run from any directory."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

audit = Path(__file__).resolve().parent
root = audit.parent
os.chdir(root)
os.environ.setdefault("LEAN_NUM_THREADS", "4")
work = root / ".lake" / "independent-audit"
work.mkdir(parents=True, exist_ok=True)
config = audit / "nanoda" / "audit-config.json"
settings = json.loads(config.read_text())
export = work / "audit.ndjson"
# The auditor exported project roots first, then printed the six comparisons first.
names = sorted(settings["pp_declars"], key=lambda name: name.startswith("Audit."))
allowed = {"propext", "Quot.sound", "Classical.choice"}
if (root / settings["export_file_path"] != export or settings["use_stdin"]
        or set(settings["permitted_axioms"]) != allowed
        or not settings["unpermitted_axiom_hard_error"]
        or not settings["unknown_pp_declar_hard_error"]
        or len(set(names)) != 30):
    sys.exit("Unexpected Nanoda configuration. Check the archived settings before replay.")


def digest(path):
    h = sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def output(*command):
    return subprocess.check_output(command, text=True).strip()


print(output("lean", "--version"))
tools = Path(output("lean", "--print-prefix")) / "bin"
print("Building the project. See .lake/independent-audit/build.log", flush=True)
with (work / "build.log").open("wb") as log:
    subprocess.run(["lake", "build", "XyeorexaFormalization"], stdout=log,
                   stderr=subprocess.STDOUT, check=True)

# Reproduce the module name used by the auditor without adding it to the library.
source = audit / "independent-lean" / "IndependentSpec.lean"
shutil.copyfile(source, work / "AuditSpec.lean")
print(digest(source), source.name, flush=True)
env = dict(os.environ, LEAN_PATH=str(work) + os.pathsep + output("lake", "env", "printenv", "LEAN_PATH"))
subprocess.run([tools / "lean", "-o", "AuditSpec.olean", "AuditSpec.lean"],
               cwd=work, env=env, check=True)
subprocess.run([tools / "leanchecker", "--verbose", "AuditSpec"], env=env, check=True)
print("Exporting", len(names), "roots and their dependencies", flush=True)
with export.open("wb") as stream:
    subprocess.run([tools / "leanexport", "AuditSpec", "--", *names],
                   env=env, stdout=stream, check=True)
checksum = digest(export)
print(checksum, export.name, flush=True)
if checksum != "530304fa9c54dc7232f30d916ad4e4f2390caaec79acf1914d6cd0207935f85f":
    print("Export bytes differ from the audited revision. Compare the statements and build inputs.")
result = output(tools / "nanoda_bin", config)
(work / "nanoda.log").write_text(result + "\n")
verdict = re.search(r"^Checked [1-9][0-9]* declarations with no errors$", result, re.M)
if not verdict or digest(export) != checksum:
    sys.exit("Missing Nanoda success or export changed during replay.")
if set(re.findall(r"^axiom ([A-Za-z0-9_.]+?)(?:\.\{|\s)", result, re.M)) != allowed:
    sys.exit("Unexpected axiom inventory.")
for name in names:
    if not re.search(r"^(?:theorem|def) " + re.escape(name) + r"[\s.:]", result, re.M):
        sys.exit("Missing declaration in Nanoda output " + name)
print(verdict.group(), "for the", len(names), "roots and their dependencies.")
print("Inspect the statements and axioms in .lake/independent-audit/nanoda.log")
