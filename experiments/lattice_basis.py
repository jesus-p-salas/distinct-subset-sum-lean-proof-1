"""Audit metric-guided and locally reordered bases against the same exact queries."""

import argparse
import csv
from fractions import Fraction
from pathlib import Path
from random import Random

from entropy_blocks import subset_sums
from lattice_basis_order import OrderWork, reorder_basis
from lattice_budget import IntegerReducedBasis, PreparedLattice, RankBudget, read_cases
from lattice_cube import CubeGate
from lattice_embedding import kernel_scale
from lattice_forms import SparseForms


METHODS = (
    "plain", "double-minimum", "double-maximum", "double-extremes", "minimum-first",
    "kernel", "kernel-double-maximum", "dominance-order", "charge-order", "kernel-charge-order",
)


def prepare(weights, method):
    minimum = min(range(len(weights)), key=weights.__getitem__)
    maximum = max(range(len(weights)), key=weights.__getitem__)
    scale = kernel_scale(weights) if method.startswith("kernel") else 1
    metric = {}
    if method in ("double-minimum", "double-extremes"):
        metric[minimum] = 2
    if method in ("double-maximum", "double-extremes", "kernel-double-maximum"):
        metric[maximum] = 2
    if method == "minimum-first":
        metric[minimum] = kernel_scale(weights)
    embedded = [w * scale for w in weights]
    basis = IntegerReducedBasis(embedded, True, coordinate_scales=metric)
    if method == "minimum-first":
        assert not any(row[minimum] for row in basis.rows[:-1])
        assert abs(basis.rows[-1][minimum]) == 1

    work = OrderWork()
    if method.endswith("-order"):
        work = reorder_basis(basis, "dominance" if method == "dominance-order" else "score")
    lattice = PreparedLattice(embedded, basis=basis)
    gate = CubeGate(lattice, False, True)
    # Charge the minimum and maximum discovery to every metric-guided run.
    selection = 2 * len(weights) if metric else 0
    setup = lattice.setup_work + gate.setup + work.setup + selection + (len(weights) if scale != 1 else 0)
    return scale, lattice, gate, work, setup


def audit_gram(lattice):
    basis = lattice.basis
    orthogonal = []
    lengths = []
    for i, row in enumerate(basis.rows):
        assert row[-1] == sum(w * value for w, value in zip(lattice.weights, row[:-1]))
        residual = list(map(Fraction, row))
        for j, (vector, length) in enumerate(zip(orthogonal, lengths)):
            multiplier = sum(a * b for a, b in zip(row, vector)) / length
            assert multiplier == Fraction(basis.projections[i][j], basis.determinants[j + 1])
            residual = [a - multiplier * b for a, b in zip(residual, vector)]
        square = sum(a * a for a in residual)
        assert square == Fraction(basis.determinants[i + 1], basis.determinants[i])
        orthogonal.append(residual)
        lengths.append(square)
    assert basis.determinants[-1] == 1 + sum(w * w for w in lattice.weights)


def audit():
    rng = Random(29197)
    tested = 0
    reductions = 0
    for n in range(2, 8):
        for rep in range(9):
            weights = [rng.randrange(5 if rep % 3 == 0 else 25) for _ in range(n)]
            if rep % 3 == 1:
                weights[0] += 1 << 45
            best = {}
            for mask, value in enumerate(subset_sums(weights[::-1])):
                rank = (mask.bit_count(), mask)
                if value not in best or rank < best[value]:
                    best[value] = rank
            targets = set(range(-1, min(30, sum(weights)) + 2))
            targets.update(best)
            targets.update(sum(weights) - target for target in tuple(targets))
            for method in METHODS:
                scale, lattice, gate, _, _ = prepare(weights, method)
                audit_gram(lattice)
                reductions += 1
                bound = RankBudget(lattice.norms, 4, gate.rank_caps())
                if method == "plain":
                    reference = bound.prefix_counts
                if method == "dominance-order":
                    assert all(after <= before for after, before in zip(bound.prefix_counts, reference))
                for target in targets:
                    mask, work = gate.solve(target * scale, canonical=True)
                    assert mask == best.get(target, (0, None))[1], (method, weights, target)
                    assert work.nodes <= bound.bound(lattice.radius_numerator(target * scale), lattice.span_denominator)
                    tested += 1
    print(f"Checked {tested} brute-force canonical queries and {reductions} independently recomputed Gram factorizations")


def measure(cases, controls):
    for case in cases:
        weights = case["weights"]
        bits, n, rep = case["bits"], len(weights), case["rep"]
        for method in METHODS:
            scale, lattice, gate, plan, setup = prepare(weights, method)
            caps = gate.rank_caps()
            bound = RankBudget(lattice.norms, 4, caps)
            if method == "plain":
                reference = bound.prefix_counts
            if method == "dominance-order":
                assert all(after <= before for after, before in zip(bound.prefix_counts, reference))
            for i, query in enumerate(case["queries"]):
                target, expected = query["target"], query["mask"]
                control = controls[(bits, n, rep, target)]
                mask, work = gate.solve(target * scale)
                assert mask == expected == (int(control["mask"]) if control["mask"] else None)
                search = work.total + (scale != 1)
                if method == "plain":
                    assert search == int(control["search"]) and work.nodes == int(control["nodes"])
                estimate = bound.bound(lattice.radius_numerator(target * scale), lattice.span_denominator)
                assert work.nodes <= estimate
                yield dict(bits=bits, n=n, rep=rep, method=method, target=target, yes=int(mask is not None), mask=mask,
                           batch_setup=setup if i == 0 else 0, cold_setup=setup, search=search, nodes=work.nodes,
                           downdate=lattice.basis.downdate_work, order_setup=plan.setup, proposals=plan.proposals,
                           accepted=plan.accepted, metric_bits=lattice.basis.reduced_metric_bits,
                           singleton_axes=caps.count(0), binary_axes=caps.count(1), all_target_bound=bound.prefix_counts[-1],
                           target_bound=estimate, certificate_setup=bound.work if i == 0 else 0,
                           factored_cold_setup=control["factored_cold_setup"],
                           factored_batch_setup=control["factored_batch_setup"], factored_search=control["factored_search"])
        print(f"Matched {bits}-bit n={n} rep={rep}", flush=True)


def classify(case, node_limit, charge_zero):
    weights = case["weights"]
    n = len(weights)
    column = max(range(n), key=weights.__getitem__)
    scale = kernel_scale(weights)
    lattice = PreparedLattice([scale * w for w in weights], True, (7, 8), {column: 2})
    forms = SparseForms(lattice, 4, (-1, 0, 1))
    gate = CubeGate(lattice, True, True, linear=forms)
    print(f"Auditing {case['bits']}-bit n={n} rep={case['rep']} with {node_limit} nodes", flush=True)
    relation, complete, work = gate.check_collisions(node_limit, charge_zero=charge_zero)
    if relation is not None:
        assert any(relation) and sum(value * w for value, w in zip(relation, weights)) == 0
    status = "collision" if relation is not None else "collision-free" if complete else "unresolved"
    print(f"{status}, {work.nodes} nodes", flush=True)
    return dict(bits=case["bits"], n=n, rep=case["rep"], column=column, scale=scale, status=status,
                nodes=work.nodes, search=work.total, basis_setup=lattice.setup_work, gate_setup=gate.setup,
                zero_budget=int(charge_zero), zero_updates=work.zero_updates, zero_rejections=work.zero_rejections,
                relation=relation)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixture", type=Path)
    parser.add_argument("reference", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--collision", nargs=3, type=int, metavar=("BITS", "N", "REP"))
    parser.add_argument("--collision-nodes", type=int, default=16_000_000)
    parser.add_argument("--charge-zero", action="store_true")
    args = parser.parse_args()
    cases = read_cases(args.fixture)
    if args.collision:
        case = next(c for c in cases if [c["bits"], len(c["weights"]), c["rep"]] == args.collision)
        rows = [classify(case, args.collision_nodes, args.charge_zero)]
    else:
        audit()
        with args.reference.open(encoding="utf-8-sig", newline="") as incoming:
            controls = {tuple(int(row[key]) for key in ("bits", "n", "rep", "target")): row
                        for row in csv.DictReader(incoming, delimiter="\t") if row["method"] == "revealed-bits"}
        rows = list(measure(cases, controls))
    with args.output.open("w", encoding="utf-8", newline="") as outgoing:
        writer = csv.DictWriter(outgoing, rows[0].keys(), delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


if __name__ == "__main__":
    main()
