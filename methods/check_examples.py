"""Check the packaged examples through the public checker and solver CLIs."""
import argparse
import json
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent


def check_rtl(left, right, expected, flags=()):
    command = [sys.executable, "-B", "polycheck/polycheck_v17.py",
               "--left", left, "--right", right, *flags]
    proc = subprocess.run(command, cwd=HERE, text=True, capture_output=True, timeout=30)
    if proc.returncode not in (0, 1) or not proc.stdout:
        raise RuntimeError(f"{right}: checker exited {proc.returncode}: {proc.stderr}")
    receipt = json.loads(proc.stdout)
    status = receipt["status"]
    if status != expected or proc.returncode != int(expected != "proved"):
        raise RuntimeError(f"{right}: expected {expected}, got {status}: {receipt['reason']}")
    print(f"{' '.join([right, *flags])} -> {status}")


def check_query(z3, case, mode, expected):
    query = HERE / "mul_uf" / case / (mode + ".smt2")
    proc = subprocess.run([z3, "-T:20", query], capture_output=True, text=True, timeout=25)
    status = proc.stdout.strip()
    if proc.returncode != 0 or status != expected:
        raise RuntimeError(f"{case}/{mode}: expected {expected}, got {status}; {proc.stderr}")
    print(f"{case}/{mode} -> {status}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--z3", help="also check the SMT-LIB examples with this Z3 executable")
    args = parser.parse_args()

    expanded = "examples/expanded.v"
    known = "mul_uf/controls/known_equal/"
    fault = "mul_uf/controls/fault/"
    check_rtl(expanded, "examples/factored.v", "proved")
    check_rtl(expanded, "examples/narrow_sum.v", "not_established")
    check_rtl(expanded, "examples/factored.v", "budget_exceeded", ["--operation-limit", "1"])
    check_rtl(known + "pre.v", known + "post.v", "proved")
    check_rtl(known + "pre.v", known + "post.v", "not_established", ["--branch-limit", "1"])
    check_rtl(fault + "pre.v", fault + "post.v", "not_established")

    if args.z3:
        for case, concrete, abstract in [
            ("controls/known_equal", "unsat", "unsat"),
            ("controls/fault", "sat", "sat"),
            ("commutativity", "unsat", "sat"),
        ]:
            check_query(args.z3, case, "concrete", concrete)
            check_query(args.z3, case, "abstract", abstract)


if __name__ == "__main__":
    main()
