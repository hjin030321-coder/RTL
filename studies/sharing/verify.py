"""Recompute delivery results from the public tables. Uses Python 3 stdlib only."""
import argparse
import csv
import hashlib
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
ARMS = ("P", "W", "H", "D")
REPEATS = ("r1", "r2")
BUDGETS = (15, 30, 60)


def check(condition, message):
    if not condition:
        raise ValueError(message)


def read_csv(path):
    with path.open(encoding="utf-8", newline="") as handle:
        return list(csv.DictReader(handle))


def read(name):
    return read_csv(HERE / "data" / (name + ".csv"))


def index(rows, *columns):
    result = {tuple(row[c] for c in columns): row for row in rows}
    check(len(result) == len(rows), f"Duplicate keys for {columns}")
    return result


def verify_sources(archive):
    entries = read_csv(HERE / "sources.csv")
    indexed = {entry["table"] for entry in entries}
    check(indexed == {p.relative_to(HERE).as_posix() for p in (HERE / "data").glob("*.csv")},
          "Manifest and data directory differ")
    for entry in entries:
        files = [(HERE, "table", "table_sha256")]
        if archive:
            files.append((archive, "archive_file", "archive_sha256"))
        for root, name, digest in files:
            rel = Path(entry[name])
            check(not rel.is_absolute() and ".." not in rel.parts, f"Expected relative path {rel}")
            actual = hashlib.sha256((root / rel).read_bytes()).hexdigest()
            check(actual == entry[digest], f"SHA-256 mismatch for {rel}")


def delivery(row, ref, cap):
    proved = row["proved"] == "True" and float(row["wall_s"]) <= cap
    eligible = bool(proved and row["delay_ns"] and ref["delay_ns"] and
                    float(row["delay_ns"]) <= float(ref["delay_ns"]) + 1e-6)
    choices = []
    if ref["proved"] == "True" and ref["delay_ns"]:
        choices.append(float(ref["area"]))
    if eligible:
        choices.append(float(row["area"]))
    area = min(choices, default=None)
    improved = ref["proved"] == "True" and area is not None and area < float(ref["area"]) - 1e-5
    return proved, eligible, area, improved


def main_study(cases):
    slots = index(read("main_slots"), "case", "rep", "arm")
    refs = {cid: slots[cid, "reference", "reference"] for cid in cases}
    expected = set(product(cases, REPEATS, ARMS))
    check(set(slots) == expected | {(cid, "reference", "reference") for cid in cases},
          "Main study slots incomplete")
    counts = defaultdict(Counter)
    for cid, rep, arm in sorted(expected):
        row = slots[cid, rep, arm]
        check(row["stratum"] == cases[cid]["stratum"], f"Stratum mismatch for {cid}")
        for cap in BUDGETS:
            proved, eligible, area, improved = delivery(row, refs[cid], cap)
            counts[row["stratum"], str(cap), rep, arm].update(
                total=1, proved=proved, candidate_delivered=eligible,
                delivered=area is not None, strict_area_improvement=improved,
                common_reference_count=refs[cid]["proved"] == "True")
    frozen = index(read("main_counts"), "stratum", "budget_s", "rep", "arm")
    check(frozen.keys() == counts.keys(), "Missing strata or budget snapshots")
    for key, totals in counts.items():
        check(all(int(frozen[key][field]) == value for field, value in totals.items()),
              f"Count mismatch for {key}")
    print("主实验 60 秒  |  首遍候选获证  达时序  含参考交付  严格省面积")
    for arm in ARMS:
        for cid in cases:
            r1 = delivery(slots[cid, "r1", arm], refs[cid], 60)
            r2 = delivery(slots[cid, "r2", arm], refs[cid], 60)
            check(r1 == r2, f"60 s repeat delivery differs {cid}/{arm}")
        total = counts["external", "60", "r1", arm] + counts["generated", "60", "r1", arm]
        print(f"{arm} / {len(cases)}          {total['proved']:4}      {total['candidate_delivered']:3}"
              f"        {total['delivered']:3}        {total['strict_area_improvement']:3}")
    return slots, refs


def comparisons(cases, slots, refs):
    ablation = index(read("ablation_slots"), "case", "arm")
    check(set(ablation) == set(product(cases, ("H", "K"))), "H/K slots incomplete")
    for arm in ("H", "K"):
        total = Counter()
        for cid in cases:
            row = ablation[cid, arm]
            proved, eligible, area, _ = delivery(row, refs[cid], 60)
            check(row["reference_receipt_sha256"] == refs[cid]["receipt_sha256"] and
                  row["source_sha256"] == cases[cid]["source_sha256"], f"H/K endpoint {cid}")
            reported = float(row["delivered_area"]) if row["delivered_area"] else None
            check(proved == (row["two_edge_certificate"] == "True") and
                  eligible == (row["candidate"] == "True") and reported == area, f"H/K delivery {cid}")
            total.update(proved=proved, eligible=eligible, delivered=area is not None,
                         capture_bytes=int(row["capture_bytes"] or 0))
        print(f"消融 {arm} 获证 {total['proved']}，达时序 {total['eligible']}，含参考交付"
              f" {total['delivered']}，记录 {total['capture_bytes']:,} 字节")
    peers = index(read("peer"), "id")
    check(set(peers) == {(cid,) for cid in cases}, "Peer cohort mismatch")
    paired = [r for r in peers.values() if r["state"] == "paired"]
    for r in paired:
        cid = r["id"]
        check(r["gate_sha256"] == slots[cid, "r1", "P"]["gate"] and
              r["source_sha256"] == cases[cid]["source_sha256"] and
              r["output_bits"] == cases[cid]["output_bits"] and r["miter_sha256"], f"Peer endpoint {cid}")
    for tool in ("fastlec", "abc"):
        successes = sum(r[tool] == "equivalent" for r in paired)
        print(f"同一 miter，{tool} 等价 {successes}/{len(paired)}，登记 {len(cases)}")
    queries = index(read("uf_queries"), "case", "model")
    for name, verdict in (("known_equal", "unsat"), ("fault", "sat")):
        for model in ("concrete", "abstract"):
            check(queries[name, model]["status"] == verdict, f"UF control {name}/{model}")
    for r in read("uf_delivery"):
        cid = r["case"]
        check(queries[cid, "concrete"]["status"] == "timeout" and
              queries[cid, "abstract"]["status"] == "unsat", f"Frozen multiplication query {cid}")
        check(r["reference_receipt_sha256"] == refs[cid]["receipt_sha256"] and
              r["source_sha256"] == cases[cid]["source_sha256"] and
              r["uf_output_bits"] == r["abc_output_bits"] == cases[cid]["output_bits"] and
              r["uf_status"] == "unsat" and r["abc_status"] == "proved", f"UF edges {cid}")
        for rep in REPEATS:
            p = slots[cid, rep, "P"]
            check(r["gate_sha256"] == p["gate"] and float(r["delivered_area"]) == delivery(p, refs[cid], 60)[2],
                  f"UF compared with P {cid}/{rep}")
        candidate = dict(proved=r["proved"], wall_s=r["total_wall_s"],
                         delay_ns=r["candidate_delay_ns"], area=r["candidate_area"])
        _, eligible, area, _ = delivery(candidate, refs[cid], 60)
        check(eligible == (r["eligible"] == "True") and area == float(r["delivered_area"]), f"UF delivery {cid}")
        print(f"UF 开发回放 {cid}  {float(r['total_wall_s']):.2f} 秒，交付面积 {area:.4f}")


def application():
    pairs = index(read("application_30s"), "case")
    for route in ("baseline", "partition", "chain"):
        passed = sum(r[route] == "proved" for r in pairs.values())
        print(f"应用 30 秒 {route} 证明通过 {passed}/{len(pairs)}")
    for r in read("application_repeats") + read("application_flat"):
        original = pairs[r["case"],]
        check(r["rtl_sha256"] == original["source_sha256"] and
              r["mapped_sha256"] == original["mapped_sha256"], f"Application endpoint {r['case']}")
    for r in read("application_history"):
        check(int(r["attempts"]) == sum(int(r[k]) for k in ("passed", "inconclusive", "counterexample")),
              f"Historical counts {r['stage']}")
    control, = read("application_control")
    check(control["original_gate_sha256"] == pairs[control["case"],]["mapped_sha256"] and
          control["word_status"] == "proved" and control["gate_status"] == "inequivalent" and
          control["rtl_out_1_hex"] == control["mapped_out_1_hex"] != control["mutant_out_1_hex"],
          "Mutated endpoint control")
    controls = {r["control"]: r for r in read("checkpoint_controls")}
    check(controls["positive-replay"]["status"] == "proved", "Positive replay")
    for name in ("polarity", "signedness", "fanout"):
        r = controls[name]
        check(r["status"] == "inequivalent" and r["original_y"] != r["faulty_y"], f"Witness {name}")
    check(sum(r["status"] == "rejected" for r in controls.values()) == 5, "Binding controls")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive-root", type=Path, help="Optional root of the original experiment archive")
    args = parser.parse_args()
    verify_sources(args.archive_root)
    rows = read("cases")
    cases = {r["id"]: r for r in rows}
    check(len(cases) == len(rows) == 11, "Registration count")
    slots, refs = main_study(cases)
    comparisons(cases, slots, refs)
    application()
    print("公开表指纹与逐表核查通过。")


if __name__ == "__main__":
    main()
