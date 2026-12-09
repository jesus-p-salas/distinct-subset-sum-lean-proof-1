"""Compare fixed exact embeddings and input-only selection of a basis."""

import argparse
import csv
from math import gcd
from pathlib import Path

from lattice_budget import PreparedLattice, RankBudget, read_cases
from lattice_cube import CubeGate


def kernel_scale(weights):
    # Short independent kernel generators have squared length at most 2 max(weights)^2.
    return (max(weights) + 1) << ((len(weights) + 2) // 2)


def measure(cases, controls):
    for case in cases:
        weights = case["weights"]
        n, bits, rep = len(weights), case["bits"], case["rep"]
        variants = {}
        for name, scale in (("plain", 1), ("two", 2), ("eight", 8), ("thirty-two", 32),
                            ("two-fifty-six", 256), ("kernel", kernel_scale(weights))):
            lattice = PreparedLattice([w * scale for w in weights], adjacent_first=True)
            gate = CubeGate(lattice, False, True)
            bound = RankBudget(lattice.norms, 4, gate.rank_caps())
            setup = lattice.setup_work + gate.setup + (n if scale != 1 else 0)
            variants[name] = (scale, lattice, gate, bound, setup)
            if name == "kernel":
                assert all(row[-1] == 0 for row in lattice.basis.rows[:-1])
                assert abs(lattice.basis.rows[-1][-1]) == scale * gcd(*weights)

        pair = ("plain", "kernel")
        chosen = min(pair, key=lambda name: (variants[name][3].prefix_counts[-1], variants[name][4]))
        shared_selection = sum(variants[name][4] + variants[name][3].work for name in pair)
        for method in (*variants, "rank-select"):
            selected = chosen if method == "rank-select" else method
            scale, lattice, gate, bound, setup = variants[selected]
            if method == "rank-select":
                setup = shared_selection
            for i, query in enumerate(case["queries"]):
                target, expected = query["target"], query["mask"]
                control = controls[(bits, n, rep, target)]
                answer, work = gate.solve(target * scale)
                assert answer == expected == (int(control["mask"]) if control["mask"] else None)
                estimate = bound.bound(lattice.radius_numerator(target * scale), lattice.span_denominator)
                assert work.nodes <= estimate
                search = work.total + (scale != 1)
                if method == "plain":
                    assert search == int(control["search"]) and work.nodes == int(control["nodes"])
                yield dict(bits=bits, n=n, rep=rep, method=method, selected=selected, scale=scale,
                           target=target, yes=int(answer is not None), mask=answer,
                           batch_setup=setup if i == 0 else 0, cold_setup=setup, search=search, nodes=work.nodes,
                           all_target_bound=bound.prefix_counts[-1], target_bound=estimate,
                           diagnostic_bound_setup=bound.work if i == 0 and method != "rank-select" else 0,
                           factored_cold_setup=control["factored_cold_setup"],
                           factored_batch_setup=control["factored_batch_setup"], factored_search=control["factored_search"])
        print(f"Matched {bits}-bit n={n} rep={rep}, selected {chosen}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixture", type=Path)
    parser.add_argument("reference", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    with args.reference.open(encoding="utf-8-sig", newline="") as incoming:
        controls = {tuple(int(row[key]) for key in ("bits", "n", "rep", "target")): row
                    for row in csv.DictReader(incoming, delimiter="\t") if row["method"] == "revealed-bits"}
    rows = list(measure(read_cases(args.fixture), controls))
    with args.output.open("w", encoding="utf-8", newline="") as outgoing:
        writer = csv.DictWriter(outgoing, rows[0].keys(), delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


if __name__ == "__main__":
    main()
