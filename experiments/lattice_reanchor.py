"""Measure exact target re-anchoring and sparse coefficient traversal."""

import argparse
import csv
from pathlib import Path
from random import Random

from entropy_blocks import subset_sums
from lattice_basis import prepare
from lattice_box import BoxProfile
from lattice_budget import RankBudget, read_cases
from lattice_cube import CubeGate, original_order


METHODS = ("dense", "sparse", "reanchored", "reanchored-box")


def make_gate(lattice, method):
    profile = BoxProfile(lattice, False) if method == "reanchored-box" else None
    return CubeGate(lattice, False, True, box=profile, sparse=method == "sparse",
                    translate=method.startswith("reanchored"))


def audit():
    rng = Random(517135)
    checked = hits = 0
    for n in range(2, 9):
        for repeat in range(12):
            weights = [rng.randrange(0, 6 if repeat % 3 == 0 else 40) for _ in range(n)]
            if repeat % 3 == 1:
                weights[0] += 1 << 43
            exact = {}
            sums = subset_sums(weights[::-1])
            for mask, total in enumerate(sums):
                rank = (mask.bit_count(), mask)
                if total not in exact or rank < exact[total]:
                    exact[total] = rank
            targets = set(rng.sample(sums, min(len(sums), 18)))
            targets.update(t + 1 for t in tuple(targets))
            targets.update((-1, sum(weights) + 1))
            for basis in ("plain", "kernel"):
                scale, lattice, _, _, _ = prepare(weights, basis)
                for method in METHODS:
                    gate = make_gate(lattice, method)
                    for target in targets:
                        mask, work = gate.solve(target * scale, canonical=True)
                        assert mask == exact.get(target, (0, None))[1], (weights, target, basis, method)
                        first, partial = gate.solve(target * scale)
                        assert (first is None) == (mask is None)
                        if first is not None:
                            assert sums[first] == target
                            hits += partial.nodes == 0
                        if first is not None and method.startswith("reanchored"):
                            size = (first.bit_count() + 1) % (n + 1)
                            sized, _ = gate.solve(target * scale, required_size=size)
                            alternatives = [m for m, value in enumerate(sums) if value == target and m.bit_count() == size]
                            assert (sized is not None) == bool(alternatives)
                            if sized is not None:
                                assert sized in alternatives
                        checked += 1
    print(f"Checked {checked} brute-force canonical queries and exact witnesses, including {hits} direct anchors", flush=True)


def measure(cases, controls):
    for case in cases:
        bits, rep, weights = case["bits"], case["rep"], case["weights"]
        n = len(weights)
        for basis in ("plain", "kernel"):
            scale, lattice, baseline, _, setup = prepare(weights, basis)
            for method in METHODS:
                gate = baseline if method == "dense" else make_gate(lattice, method)
                full_setup = setup + gate.setup - baseline.setup
                cap = RankBudget(lattice.norms, 4, gate.rank_caps())
                for i, query in enumerate(case["queries"]):
                    target, expected = query["target"], query["mask"]
                    mask, work = gate.solve(target * scale)
                    ref = controls[(bits, n, rep, target)]
                    assert mask == expected == (int(ref["mask"]) if ref["mask"] else None)
                    assert work.nodes <= cap.bound(lattice.radius_numerator(target * scale), lattice.span_denominator)
                    yield dict(bits=bits, n=n, rep=rep, basis=basis, method=method, target=target,
                               yes=int(mask is not None), mask=mask, setup=full_setup if i == 0 else 0,
                               cold_setup=full_setup, search=work.total + (scale != 1), nodes=work.nodes,
                               anchor_work=work.anchor_work, direct_anchor=int(work.nodes == 0 and mask is not None),
                               center_terms=work.center_terms, sparse_updates=work.sparse_updates,
                               factored_setup=ref["setup"] if i == 0 else 0,
                               factored_cold_setup=ref.get("cold_setup", ref["setup"]), factored_search=ref["search"])
        print(f"Matched {bits}-bit n={n} rep={rep}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixture", type=Path)
    parser.add_argument("reference", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--original", action="store_true")
    args = parser.parse_args()
    audit()
    with args.reference.open(encoding="utf-8-sig", newline="") as incoming:
        controls = {}
        for row in csv.DictReader(incoming, delimiter="\t"):
            if args.original:
                if row["method"] != "adjacent-3/4":
                    continue
                row.update(bits=row["width"].removeprefix("uniform"), setup=row["prepared_factored_setup"],
                           search=row["prepared_factored_search"], cold_setup=row["factored_setup"])
            controls[tuple(int(row[key]) for key in ("bits", "n", "rep", "target"))] = row
    cases = read_cases(args.fixture)
    rows = list(measure(original_order(cases) if args.original else cases, controls))
    with args.output.open("w", encoding="utf-8", newline="") as outgoing:
        writer = csv.DictWriter(outgoing, rows[0].keys(), delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


if __name__ == "__main__":
    main()
