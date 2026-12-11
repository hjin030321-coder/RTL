"""Map the packaged 8-bit factored RTL to LUT6 and verify the actual BLIF."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


def run(argv, work, log):
    result = subprocess.run(argv, cwd=work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            text=True, timeout=60)
    (work / log).write_text(result.stdout)
    if result.returncode:
        raise SystemExit(f"{argv[0]} failed; see {work / log}")
    return result.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="a new directory for the netlists and receipts")
    args = parser.parse_args()
    abc = shutil.which("yosys-abc") or shutil.which("berkeley-abc") or shutil.which("abc")
    yosys = shutil.which("yosys")
    if not (abc and yosys):
        parser.exit(1, "Install Yosys and a Berkeley ABC executable on PATH.\n")
    work = args.output.resolve()
    work.mkdir(parents=True, exist_ok=False)
    for archived, local in [("expanded.v", "input.v"), ("factored.v", "candidate.v")]:
        shutil.copyfile(ROOT / "methods" / "examples" / archived, work / local)

    proof = run([sys.executable, "-B", str(ROOT / "methods/polycheck/polycheck_v17.py"),
                 "--left", "input.v", "--right", "candidate.v"], work, "source.json")
    if json.loads(proof)["status"] != "proved":
        raise SystemExit("Source equivalence was not established.")

    run([yosys, "-p", "read_verilog candidate.v; synth -top dot -noabc; aigmap; "
         "write_blif lowered.blif"], work, "lower.log")
    run([abc, "-c", "read_blif lowered.blif; strash; if -K 6; write_blif mapped.blif"],
        work, "map.log")
    if not (work / "mapped.blif").is_file():
        raise SystemExit("No mapped BLIF; see map.log")
    log = run([abc, "-c", "cec lowered.blif mapped.blif"], work, "cec.log")
    if not re.search(r"^Networks are equivalent\b", log, re.MULTILINE):
        raise SystemExit("Mapped equivalence was not established; see cec.log")
    names = ("input.v", "candidate.v", "lowered.blif", "mapped.blif")
    hashes = {n: hashlib.sha256((work / n).read_bytes()).hexdigest() for n in names}
    receipt = {"source_equivalence": "proved", "candidate_lowering": "trusted_yosys",
               "lowered_to_lut6_cec": "proved", "sha256": hashes}
    (work / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print("Source RTL equivalence and LUT6 netlist CEC passed.")
    print(f"Mapped netlist and proof receipt: {work}")


if __name__ == "__main__":
    main()
