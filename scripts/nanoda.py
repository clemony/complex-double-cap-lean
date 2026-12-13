"""Export named results and their full dependency closure to the bundled Rust checker."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--volume", action="store_true", help="only export the standalone volume results")
args = parser.parse_args()
os.environ.setdefault("LEAN_NUM_THREADS", "4")
mode = "volume" if args.volume else "all"
work = Path(".lake") / "replay"
work.mkdir(parents=True, exist_ok=True)
export = work / (mode + ".ndjson")
config = work / (mode + ".json")
module = "XyeorexaFormalization.ExactDual" if args.volume else "XyeorexaFormalization"
results = ["theorem2", "fixed_mass", "finite_endpoint", "critical_mass_zero", "finite_dual_max"]
if not args.volume:
    results.extend(["twoStep_density", "square_cutoff_error", "square_compact", "nonvanishing",
                    "second_variation", "projective_and_montina", "theorem3", "rigidity",
                    "montina", "theorem3_direct", "montina_original"])
names = ["Xyeorexa." + s for s in results]
allowed = ["propext", "Quot.sound", "Classical.choice"]


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as src:
        for chunk in iter(lambda: src.read(1048576), b""):
            h.update(chunk)
    return h.hexdigest()


def read_command(*argv):
    return subprocess.check_output(argv, text=True).strip()


print(read_command("lean", "--version"))
bin_dir = Path(read_command("lean", "--print-prefix")) / "bin"
exporter = bin_dir / "leanexport"
checker = bin_dir / "nanoda_bin"
for binary in (exporter, checker):
    print(f"{digest(binary)}  {binary.name}")
print("Building", module, flush=True)
build = subprocess.run(["lake", "build", module], text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
if build.returncode:
    sys.exit(build.stdout)
print(build.stdout.strip().splitlines()[-1])
print("Exporting the transitive dependencies of", ", ".join(names), flush=True)
with export.open("wb") as stream:
    subprocess.run(["lake", "env", str(exporter), module, "--", *names],
                   stdout=stream, check=True)
with export.open("rb") as stream:
    print(stream.readline().decode().strip())
checksum = digest(export)
print(f"{checksum}  {export.name}  ({export.stat().st_size} bytes)")
settings = {
    "use_stdin": False, "export_file_path": str(export),
    "permitted_axioms": allowed, "unpermitted_axiom_hard_error": True,
    "nat_extension": True, "string_extension": True, "num_threads": 4,
    "print_success_message": True, "print_axioms": True, "pp_declars": names,
    "pp_to_stdout": True, "unknown_pp_declar_hard_error": True, "pp_options": {"proofs": False},
}
config.write_text(json.dumps(settings, indent=2) + "\n")
print("Running Nanoda with", config.read_text(), flush=True)
out = read_command(str(checker), str(config))
print(out)
if not re.search(r"Checked [1-9][0-9]* declarations with no errors", out):
    sys.exit("Missing a clean typechecking and printing verdict.")
for name in names:
    if not re.search(r"^theorem " + re.escape(name) + r"[\s.:]", out, re.M):
        sys.exit(f"Missing exported theorem {name}.")
if set(re.findall(r"^axiom ([A-Za-z0-9_.]+?)(?:\.\{|\s)", out, re.M)) != set(allowed):
    sys.exit("Unexpected axiom inventory.")
if digest(export) != checksum:
    sys.exit("The export changed during the run.")
print("NANODA REPLAY PASSED for", len(names), "named results and their dependencies")
