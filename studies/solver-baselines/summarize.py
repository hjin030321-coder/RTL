"""Recount the three predeclared slices of the 64-bit source validation study."""
from collections import Counter
import csv
from pathlib import Path

with Path(__file__).with_name("attempts.csv").open(newline="") as stream:
    rows = list(csv.DictReader(stream))

arms = ("z3", "bitwuzla", "cvc5", "poly_v11", "poly_v17")
cases = {"bilinear64", "piecewise_quad64", "color_matrix64"}
slices = (("original", "5", 3), ("original", "15", 1), ("control", "5", 1))
if len(rows) != 75:
    raise ValueError("expected 75 recorded trials")
print("backend      proved@5s   proved@15s   witness@5s")
for arm in arms:
    cells = []
    for kind, budget, repeats in slices:
        group = [r for r in rows if (r["arm"], r["kind"], r["budget"]) == (arm, kind, budget)]
        keys = {(r["case"], r["rep"]) for r in group}
        if len(keys) != len(group) or Counter(r["case"] for r in group) != {c: repeats for c in cases}:
            raise ValueError(f"incomplete or duplicated trials: {arm}, {kind}, {budget}")
        desired = "proved" if kind == "original" else "inequivalent"
        cells.append(f"{sum(r['status'] == desired for r in group)}/{len(group)}")
    print(f"{arm:12} {cells[0]:10} {cells[1]:12} {cells[2]}")
