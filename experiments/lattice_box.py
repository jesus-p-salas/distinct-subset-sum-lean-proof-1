"""Exact projected cube widths and arithmetic steps for lattice enumeration."""

import argparse
import csv
from dataclasses import dataclass
from fractions import Fraction
from math import gcd
from pathlib import Path
from random import Random

from entropy_blocks import subset_sums
from lattice_basis import prepare
from lattice_budget import RankBudget, read_cases
from lattice_cube import CubeGate, original_order


@dataclass
class BoxAxis:
    radius: int
    square: int
    divisor: int
    period: int
    inverse: int
    rank_cap: int


class BoxProfile:
    def __init__(self, lattice, progression=True, digits=(0, 1)):
        self.digits = digits
        self.setup = 0
        self.axes = []
        basis = lattice.basis
        residual = [row[:-1] for row in basis.rows]
        n = lattice.n
        self.setup += n * n
        for i, direction in enumerate(residual):
            before, after = basis.determinants[i:i + 2]
            width = sum(abs(value) for value in direction) * (digits[-1] - digits[0])
            common = gcd(*direction) if progression else 1
            divisor = gcd(common, after) if common else 1
            period = common // divisor if common else 1
            if divisor > 1 and period == 1:
                _, _, _, slope, effects = lattice.levels[i]
                tested = [slope // 2, *(value // 2 for value in effects)]
                if all(value % divisor == 0 for value in tested):
                    divisor = 1
                self.setup += len(tested)
            inverse = pow(after // divisor, -1, period) if period > 1 else 0
            self.axes.append(BoxAxis(width, width * width, divisor, period, inverse, width // (after * period)))
            self.setup += n * (2 if progression else 1) + 4 + int(period > 1)
            for j in range(i + 1, n):
                cross = basis.projections[j][i]
                residual[j] = [(after * value - cross * entry) // before
                               for value, entry in zip(residual[j], direction)]
                self.setup += n
        self.directions = residual


class CompletionEnergy:
    """Maximum energy the still-unassigned axes can contribute to a binary point."""

    def __init__(self, lattice, box):
        self.limit = []
        cumulative = Fraction(0)
        for i, axis in enumerate(box.axes):
            before, after = lattice.basis.determinants[i:i + 2]
            cumulative += Fraction(axis.square, before * after)
            self.limit.append(int(cumulative * after))
        self.setup = 2 * lattice.n


def audit():
    rng = Random(49137)
    cases = classifications = 0
    for n in range(2, 9):
        for rep in range(10):
            weights = [rng.randrange(4 if rep % 3 == 0 else 40) for _ in range(n)]
            if rep % 3 == 1:
                weights[0] += 1 << 45
            exact = {}
            brute = subset_sums(weights[::-1])
            for mask, value in enumerate(brute):
                rank = (mask.bit_count(), mask)
                if value not in exact or rank < exact[value]:
                    exact[value] = rank
            targets = set(rng.sample(brute, min(len(brute), 16)))
            targets.update(t + 1 for t in tuple(targets))
            targets.update((0, -1, sum(weights), sum(weights) + 1))
            for method in ("plain", "kernel", "kernel-charge-order"):
                scale, lattice, _, _, _ = prepare(weights, method)
                profile = BoxProfile(lattice)
                for completion in (None, CompletionEnergy(lattice, profile)):
                    gate = CubeGate(lattice, False, True, box=profile, completion=completion)
                    cap = RankBudget(lattice.norms, 4, gate.rank_caps())
                    for target in targets:
                        mask, work = gate.solve(target * scale, canonical=True)
                        assert mask == exact.get(target, (0, None))[1]
                        assert work.nodes <= cap.bound(lattice.radius_numerator(target * scale), lattice.span_denominator)
                        cases += 1
                collision = CubeGate(lattice, True, True, box=BoxProfile(lattice, digits=(-1, 0, 1)))
                relation, complete, _ = collision.check_collisions(100_000, charge_zero=True)
                assert complete and (relation is None) == (len(exact) == len(brute))
                if relation is not None:
                    assert any(relation) and sum(a * b for a, b in zip(weights, relation)) == 0
                classifications += 1
    print(f"Checked {cases} brute-force canonical queries and {classifications} exact ternary diagnostics", flush=True)


def measure(cases, controls):
    for case in cases:
        weights = case["weights"]
        bits, n, rep = case["bits"], len(weights), case["rep"]
        for basis_method in ("plain", "kernel"):
            scale, lattice, reference, _, setup = prepare(weights, basis_method)
            for box_method in ("no-box", "width", "width-step", "completed-width"):
                box = None if box_method == "no-box" else BoxProfile(lattice, box_method == "width-step")
                completion = CompletionEnergy(lattice, box) if box_method == "completed-width" else None
                gate = reference if box is None else CubeGate(lattice, False, True, box=box, completion=completion)
                extra = gate.setup - reference.setup
                caps = gate.rank_caps()
                bound = RankBudget(lattice.norms, 4, caps)
                for i, query in enumerate(case["queries"]):
                    target, expected = query["target"], query["mask"]
                    mask, work = gate.solve(target * scale)
                    ref = controls[(bits, n, rep, target)]
                    assert mask == expected == (int(ref["mask"]) if ref["mask"] else None)
                    estimate = bound.bound(lattice.radius_numerator(target * scale), lattice.span_denominator)
                    assert work.nodes <= estimate
                    yield dict(bits=bits, n=n, rep=rep, basis=basis_method, box=box_method, target=target,
                               yes=int(mask is not None), mask=mask, setup=setup + extra if i == 0 else 0,
                               cold_setup=setup + extra, box_setup=extra if i == 0 else 0,
                               search=work.total + (scale != 1), nodes=work.nodes, box_tests=work.box_tests,
                               roots_saved=work.box_roots_saved, box_steps=work.box_steps, singleton_axes=caps.count(0),
                               completion_rejections=work.completion_rejections,
                               step_axes=sum(axis.period > 1 or axis.divisor > 1 for axis in box.axes) if box else 0,
                               all_target_bound=bound.prefix_counts[-1], target_bound=estimate,
                               factored_setup=ref["setup"] if i == 0 else 0,
                               factored_cold_setup=ref.get("cold_setup", ref["setup"]),
                               factored_search=ref["search"])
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
