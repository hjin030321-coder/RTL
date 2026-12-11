"""Regenerate the public extracts from an original experiment directory."""

import argparse
import csv
import hashlib
import io
import json
from collections import Counter, defaultdict
from pathlib import Path


def csv_bytes(rows):
    buffer = io.StringIO(newline="")
    writer = csv.DictWriter(buffer, fieldnames=list(rows[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    return buffer.getvalue().encode()


def fields(row, names):
    return {name: row[name] for name in names.split()}


def build(root):
    provenance = []
    outputs = {}
    notes = {}

    def read(name, dest):
        data = (root / name).read_bytes()
        provenance.append(dict(source=name, output=dest, sha256=hashlib.sha256(data).hexdigest()))
        return data

    def table(name, dest="milestones.json"):
        return list(csv.DictReader(io.StringIO(read(name, dest).decode())))

    def record(name, dest="milestones.json"):
        return json.loads(read(name, dest))

    notes["R1_gate_controls"] = [
        fields(r, "case stage stage_status proof_status area depth")
        for r in table("run_v1/results.csv")
        if r["stage"] in {"compress2rs_if6", "joint", "tree"}
    ]
    notes["R2_gate_controls"] = [
        fields(r, "case case_status strategy area depth proof")
        for r in table("study_v2/results.csv")
        if not r["window"] and r["strategy"] in {"seed", "best_candidate", "none_joint", "maj_joint", "global_mfs2"}
    ]
    notes["R3_joint_solver"] = fields(record("study_v3_final/audit.json")["counts"],
                                      "matched_arm_requests joint_solver_timeout joint_selected_fallback")
    notes["R4_direct_extraction"] = fields(record("study_v4_final/audit.json")["counts"],
                                           "source_only_workers_checked direct_witnesses_replayed independent_final_cec_proved")
    notes["R4_square_post"] = [
        fields(r, "variant status area depth")
        for r in table("study_v4_final/results.csv")
        if r["case"] == "square" and r["phase"] == "post" and r["variant"].endswith("_area")
    ]

    flows = {}
    for r in table("study_v5_final/candidates.csv"):
        key = r["case"], r["flow"]
        if flows.setdefault(key, r["status"]) != r["status"]:
            raise ValueError(f"Inconsistent flow verdict for {key}")
    notes["R5_unique_flows"] = Counter(flows.values())
    notes["R6_composition"] = record("study_v6_final/result.json")["composition_counts"]
    for key, study, case in [
        ("R5_fir", "study_v5_final", "fir4_shared8"),
        ("R6_fir", "study_v6_final", "fir4_shared8"),
        ("R7_interleaved", "study_v7_controls_final", "factor_interleaved8"),
    ]:
        notes[key] = [
            fields(r, "case arm flow lut level")
            for r in table(study + "/summary.csv")
            if r["case"] == case and r["policy"] == "area"
        ]
    mux = next(c for c in record("study_v8_asic_candidates/result.json")["cases"] if c["case"] == "mux_shared_mac16")
    memberships = {
        r["flow_id"]: r["pool_memberships"] for r in record("study_v8_asic_candidates_request.json")
        if r["case"] == mux["case"]
    }
    notes["R8_mux_shared_mac16_asap7"] = [
        {"flow": key, "memberships": memberships[key], **fields(value["metrics"], "area_library_units delay_ps")}
        for key, value in mux["flows"].items() if key in {"f000", "f003"}
    ]

    name = "v10_strict_area.csv"
    comparison_path = "study_v10_final/comparison.json"
    comparison = record(comparison_path, name)
    rows = []
    for series in comparison["comparisons"]:
        if series["policy"] != "area":
            continue
        for r in series["rows"]:
            rows.append(dict(case=r["case"], backend=series["target"], scope=series["scope"],
                             rules_area=r["rules"]["area"], rules_delay=r["rules"]["delay"],
                             egraph_area=r["egraph"]["area"], egraph_delay=r["egraph"]["delay"],
                             outcome=r["comparison"]))
    outputs[name] = csv_bytes(rows)
    notes["R9_R10_coverage"] = fields(record(comparison_path)["coverage"], "combined_cases combined_unique_flows new_flows supplement_cases")
    notes["R11_proof_coverage"] = record("summary_v11_final/summary.json")["counts"]
    notes["R12_process"] = fields(record("summary_v12_final/result.json")["totals"],
                                  "planned_targets original_coverage staged_supplemental_union monolithic_supplemental_union monolithic_faster_in_all_process_comparisons")
    notes["R12_retest"] = [
        fields(r, "case target role monolithic_proved chain_proved monolithic_process_s chain_process_s")
        for r in table("summary_v12_final/timings.csv")
    ]
    notes["R13_warm_seed"] = [
        fields(r, "cohort left right planned win tie loss unavailable")
        for r in table("summary_warm_v13_final/counts.csv") if r["context"] == "lut_zero" and r["policy"] == "area"
    ]
    repeat_counts = defaultdict(Counter)
    for r in table("summary_repeat_v13_final_b/verification_by_case_target_route.csv"):
        counts = repeat_counts[r["route"]]
        counts["planned_targets"] += 1
        counts["available_targets"] += r["endpoint_available"] == "True"
        counts["proved_trials"] += int(r["qualified_proofs"])
        counts["three_proofs_targets"] += int(r["qualified_proofs"]) == 3
    notes["R13_three_repeats"] = repeat_counts
    notes["V14_cec"] = fields(record("diagnostics_v14_20261202/audit.json"),
                              "source_cases source_proofs_added cec_trials cec_proved")

    v15 = "followup_v15_20261203/tables/summary.json"
    source_counts = defaultdict(Counter)
    for r in record(v15)["source"]:
        source_counts[r["arm"]].update(fields(r, "attempts proved"))
    notes["V15_source_proofs"] = source_counts
    name = "v15_delivery.csv"
    summary = record(v15, name)
    delivery = {(r["case"], r["target"], r["route"]): r for r in summary["delivery"]}
    rows = []
    for endpoint in summary["targets"]:
        row = fields(endpoint, "case target original_area original_delay candidate_area candidate_delay candidate_timing_eligible baseline_proved")
        for route in ("direct", "poly_v11"):
            trial = delivery[row["case"], row["target"], route]
            row[f"{route}_proved"] = trial["candidate_proved"]
            row[f"{route}_trials"] = trial["attempts"]
            row[f"{route}_selected_area_median"] = trial["selected_area"]["median"]
        rows.append(row)
    outputs[name] = csv_bytes(rows)

    notes["V16_external_source"] = fields(record("external_holdout_v16_20261203/run_final/audit.json"),
                                         "source_families formed_pairs planned attempted proof_statuses")
    v17 = "transfer_v17_20261203/"
    notes["V17_heldout_pairs"] = [
        {"module": r["case"].split("_", 1)[1], **fields(r, "generation_status status"), "unchanged": r.get("unchanged")}
        for r in record(v17 + "heldout_source_final/pairs.json")["pairs"] if r["pair"] == "multipass"
    ]
    name = "v17_transfer.csv"
    rows = []
    for cohort, audit, summary in [
        ("development", "dev_source_final/audit.json", "development_summary.json"),
        ("heldout", "heldout_source_final/audit.json", "heldout_summary.json"),
    ]:
        notes["V17_" + cohort + "_source"] = fields(record(v17 + audit), "source_families formed_pairs planned attempted proof_statuses")
        aggregate = record(v17 + summary, name)
        for endpoint in aggregate["endpoints"]:
            # Use module labels. The historical identifiers also included project prefixes.
            row = dict(cohort=cohort, case=endpoint["case"].split("_", 1)[1], backend=endpoint["target"],
                       mapping=endpoint["candidate_mapping_status"])
            for who in ("original", "candidate"):
                metrics = endpoint[who + "_metrics"]
                for metric in ("area", "delay"):
                    row[f"{who}_{metric}"] = metrics[metric] if metrics else None
            row["direct_cec_proved"] = endpoint["direct_cec"].get("proved", 0)
            row["same_source_cec_proved"] = endpoint["candidate_same_source_cec"].get("proved", 0)
            row["cec_slots_each"] = sum(endpoint["direct_cec"].values())
            for route in endpoint["routes"]:
                if route["threshold"] == 10 and route["source_budget"] in (5, None):
                    # Every repeat in this preselected slice returned the same area.
                    areas = route["proved_areas"]
                    if len(areas) != 3 or any(area != areas[0] for area in areas):
                        raise ValueError("V17 repeated delivery areas differ")
                    row[route["route"] + "_selected_area_T10"] = areas[0]
            rows.append(row)
    outputs[name] = csv_bytes(rows)
    notes["V17_heldout_delivery"] = record(v17 + "heldout_delivery_final/audit.json")["summary"]
    outputs["milestones.json"] = (json.dumps(notes, indent=2, ensure_ascii=False) + "\n").encode()

    for study, filenames in [
        ("study_v5_final", ("word_ir_v5.py", "word_egraph_v5.py", "test_word_ir_v5.py", "test_word_egraph_v5.py")),
        ("study_v7_controls_final", ("multipass_algebraic_v7.py", "test_multipass_v7.py")),
        ("study_v8_lut_final", ("word_egraph_v8.py",)),
        ("study_v9_final", ("baseline_v9.py", "test_baseline_v9.py")),
        ("study_v10_final", ("word_egraph_v10.py", "test_word_egraph_v10.py")),
    ]:
        for filename in filenames:
            dest = "word_search/" + filename
            data = read(f"{study}/code/experiments/egraph_joint_20261127/{filename}", dest)
            if filename == "word_egraph_v8.py":
                # The unused schema import adds archive-specific dependency paths at import time.
                # Users install egglog normally. The word engine never calls that Boolean schema.
                if data.count(b"\nimport schema\n") != 1:
                    raise ValueError("Unexpected version of the R8 module")
                data = data.replace(b"\nimport schema\n", b"\n")
            outputs[dest] = data
    outputs["sources.csv"] = csv_bytes(provenance)
    return outputs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("original", type=Path, help="original egraph_joint_20261127 experiment directory")
    parser.add_argument("--output", type=Path, help="write to this directory (default: verify bundled extracts)")
    args = parser.parse_args()
    outputs = build(args.original)
    if args.output:
        for name, data in outputs.items():
            dest = args.output / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(data)
        print(f"Wrote {len(outputs)} files")
    else:
        here = Path(__file__).resolve().parent
        mismatches = [name for name, data in outputs.items() if not (here / name).is_file() or (here / name).read_bytes() != data]
        if mismatches:
            raise SystemExit("Differences: " + ", ".join(mismatches))
        print(f"Matched {len(outputs)} bundled files against the original experiment directory")


if __name__ == "__main__":
    main()
