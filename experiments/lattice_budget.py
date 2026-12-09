"""Exact, input-prepared sphere queries and a shared-radius node certificate."""

import argparse
import csv
import json
from bisect import bisect_left
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import accumulate
from math import isqrt
from pathlib import Path
from random import Random

from entropy_blocks import ReducedBasis, subset_sums


VARIANTS = (
    ("full-3/4", False, (3, 4)),
    ("adjacent-3/4", True, (3, 4)),
    ("adjacent-5/8", True, (5, 8)),
    ("adjacent-1/2", True, (1, 2)),
)


def rank_histogram(norm, granularity, cap, max_rank):
    if max_rank <= cap:
        charges = defaultdict(int)
        for rank in range(max_rank + 1):
            charges[int(norm * rank * rank * granularity)] += 1
        return charges, max_rank + 1

    # Use inverse-square-root bin endpoints when ranks outnumber bins.
    p, q = (norm * granularity).as_integer_ratio()
    charges = {}
    previous = 0
    for cost in range(cap + 1):
        cumulative = 1 + min(max_rank, isqrt(((cost + 1) * q - 1) // p))
        if cumulative > previous:
            charges[cost] = cumulative - previous
        previous = cumulative
    return charges, cap + 1


class RankBudget:
    """Count a superset of rank vectors by rounding each charge down."""

    def __init__(self, norms, granularity, rank_caps=None, track_depth=False):
        self.granularity = granularity
        cap = 4 * len(norms) * granularity
        active = {0: 1}
        all_levels = [1] + [0] * cap
        self.histogram_bins = self.convolution_checks = self.depth_updates = 0
        self.depth_counts = [1] if track_depth else None
        for i in reversed(range(len(norms))):
            norm = norms[i]
            max_rank = isqrt(int(4 * len(norms) / norm))
            if rank_caps is not None and rank_caps[i] is not None:
                max_rank = min(max_rank, rank_caps[i])
            if not max_rank:
                for cost, count in active.items():
                    all_levels[cost] += count
                self.depth_updates += len(active)
                if self.depth_counts is not None:
                    self.depth_counts.append(self.depth_counts[-1])
                continue

            charges, visits = rank_histogram(norm, granularity, cap, max_rank)
            self.histogram_bins += visits

            following = defaultdict(int)
            for cost, count in active.items():
                for charge, multiplicity in charges.items():
                    self.convolution_checks += 1
                    if cost + charge > cap:
                        break
                    following[cost + charge] += count * multiplicity
            for cost, count in following.items():
                all_levels[cost] += count
            self.depth_updates += len(following)
            active = following
            if self.depth_counts is not None:
                self.depth_counts.append(sum(active.values()))
                self.depth_updates += len(active)
        self.prefix_counts = list(accumulate(all_levels))

    @property
    def work(self):
        return (self.histogram_bins + self.convolution_checks + self.depth_updates
                + len(self.prefix_counts))

    def bound(self, radius_numerator, radius_denominator):
        if radius_numerator < 0:
            return 1
        cutoff = 4 * self.granularity * radius_numerator // radius_denominator
        return self.prefix_counts[cutoff]


@dataclass
class SearchWork:
    nodes: int = 0
    center_terms: int = 0
    intervals: int = 0
    branches: int = 0
    witness_terms: int = 0

    @property
    def total(self):
        return self.nodes + self.center_terms + self.intervals + self.branches + self.witness_terms


class IntegerReducedBasis:
    """Exact LLL with leading Gram determinants and integer GS numerators."""

    def __init__(self, weights, adjacent_first=False, lovasz=(3, 4), coordinate_scales=None):
        n = len(weights)
        self.rows = [[int(i == j) for j in range(n)] + [w] for i, w in enumerate(weights)]
        self.rounds = self.swaps = self.tests = 0
        self.updates = n * (n + 1) // 2
        self.downdate_work = 0
        if coordinate_scales:
            self.determinants = [1]
            diagonal_products = [1]
            for i, weight in enumerate(weights):
                square = coordinate_scales.get(i, 1) ** 2
                self.determinants.append(square * self.determinants[-1] + weight * weight * diagonal_products[-1])
                diagonal_products.append(square * diagonal_products[-1])
            self.projections = [[weights[i] * weights[j] * diagonal_products[j] for j in range(i)] for i in range(n)]
            self.updates += 2 * n + n * (n - 1) // 2
        else:
            self.determinants = list(accumulate((w * w for w in weights), initial=1))
            self.projections = [[weights[i] * weights[j] for j in range(i)] for i in range(n)]
        self.reduce_complement(0, adjacent_first, lovasz)
        self.reduced_metric_bits = max(value.bit_length() for value in self.determinants)
        if coordinate_scales:
            for column, scale in coordinate_scales.items():
                if scale != 1:
                    self.downdate(column, 1 - scale * scale)

    @classmethod
    def from_rows(cls, rows, locked_prefix, adjacent_first=True, lovasz=(3, 4), reduce_locked=True):
        basis = cls.__new__(cls)
        basis.rows = [list(row) for row in rows]
        n = len(rows)
        basis.rounds = basis.swaps = basis.tests = basis.updates = basis.downdate_work = 0
        gram = []
        for row in rows:
            nonzero = [(j, value) for j, value in enumerate(row) if value]
            gram.append([sum(value * other[j] for j, value in nonzero) for other in rows[:len(gram) + 1]])
            basis.updates += len(row) + len(nonzero) * len(gram)
        basis.determinants = [1]
        for i in range(n):
            pivot = gram[i][i]
            assert pivot > 0, "The supplied rows must be independent."
            previous = basis.determinants[-1]
            basis.determinants.append(pivot)
            for j in range(i + 1, n):
                for k in range(i + 1, j + 1):
                    gram[j][k] = (pivot * gram[j][k] - gram[j][i] * gram[k][i]) // previous
                    basis.updates += 1
        basis.projections = [row[:-1] for row in gram]
        basis.updates += n
        basis.reduce_complement(locked_prefix, adjacent_first, lovasz, reduce_locked)
        basis.reduced_metric_bits = max(value.bit_length() for value in basis.determinants)
        return basis

    def reduce_complement(self, locked_prefix, adjacent_first, lovasz, reduce_locked=True):
        n = len(self.rows)
        start = max(1, locked_prefix)
        k = start
        reduction_floor = 0 if reduce_locked else locked_prefix
        numerator, denominator = lovasz
        while k < n:
            can_swap = k > locked_prefix or not locked_prefix
            end = k - 1 if adjacent_first and can_swap else reduction_floor
            for j in range(k - 1, end - 1, -1):
                self.rounds += 1
                self.reduce(k, j)
            if not can_swap:
                k += 1
                continue
            self.tests += 1
            before, current, after = self.determinants[k - 1:k + 2]
            adjacent = self.projections[k][k - 1]
            pivot = before * after + adjacent * adjacent
            if denominator * pivot >= numerator * current * current:
                if adjacent_first:
                    for j in range(k - 2, reduction_floor - 1, -1):
                        self.rounds += 1
                        self.reduce(k, j)
                k += 1
                continue
            self.swap(k, before, current, after, adjacent, pivot)
            k = max(start, k - 1)

    def downdate(self, column, change):
        """Restore one primal coordinate's metric by an exact Gram rank-one update."""
        old, cross = self.determinants, self.projections
        updated = [1]
        residual = [row[column] for row in self.rows]
        n = len(self.rows)
        self.downdate_work += n
        for i, value in enumerate(residual):
            before, after = old[i:i + 2]
            prefix = updated[-1]
            updated.append((after * prefix + change * value * value) // before)
            for j in range(i + 1, n):
                entry = cross[j][i]
                cross[j][i] = (prefix * entry + change * value * residual[j]) // before
                residual[j] = (after * residual[j] - entry * value) // before
            self.downdate_work += 1 + 2 * (n - i - 1)
        self.determinants = updated

    def reduce(self, k, j):
        cross = self.projections
        denominator = self.determinants[j + 1]
        quotient, remainder = divmod(cross[k][j], denominator)
        if 2 * remainder > denominator or (2 * remainder == denominator and quotient % 2):
            quotient += 1
        if quotient:
            self.rows[k] = [x - quotient * y for x, y in zip(self.rows[k], self.rows[j])]
            for i in range(j):
                cross[k][i] -= quotient * cross[j][i]
            cross[k][j] -= quotient * denominator
            self.updates += len(self.rows[k]) + j + 1

    def swap(self, k, before, current, after, adjacent, pivot):
        cross = self.projections
        self.swaps += 1
        self.rows[k - 1], self.rows[k] = self.rows[k], self.rows[k - 1]
        for j in range(k - 1):
            cross[k - 1][j], cross[k][j] = cross[k][j], cross[k - 1][j]
        self.determinants[k] = pivot // current
        for i in range(k + 1, len(self.rows)):
            left, right = cross[i][k - 1], cross[i][k]
            cross[i][k - 1] = (before * right + adjacent * left) // current
            cross[i][k] = (after * left - adjacent * right) // current
        self.updates += k + 2 * (len(self.rows) - k - 1)


class PreparedLattice:
    def __init__(self, weights, adjacent_first=False, lovasz=(3, 4), coordinate_scales=None, basis=None):
        self.weights = weights
        self.n = len(weights)
        self.total = sum(weights)
        self.basis = basis if basis is not None else IntegerReducedBasis(weights, adjacent_first, lovasz, coordinate_scales)
        gram, cross = self.basis.determinants, self.basis.projections
        self.span_denominator = gram[-1]
        self.projection_terms = 0
        self.max_determinant_bits = max(value.bit_length() for value in gram)
        self.norms = [Fraction(4 * gram[i + 1], gram[i]) for i in range(self.n)]
        count = self.product_bound = 1
        for norm in reversed(self.norms):
            count *= 1 + isqrt(int(4 * self.n / norm))
            self.product_bound += count

        # Apply each fraction-free orthogonalization step to just two dot products.
        offsets = [sum(row[:-1]) for row in self.basis.rows]
        slopes = [2 * row[-1] for row in self.basis.rows]
        self.projection_terms += self.n * (self.n + 1)
        self.levels = []
        for i in range(self.n):
            before, after = gram[i:i + 2]
            orthogonal = [2 * cross[j][i] for j in range(i + 1, self.n)]
            self.levels.append((before, after, offsets[i], slopes[i], orthogonal))
            self.projection_terms += len(orthogonal)
            for j in range(i + 1, self.n):
                projection = cross[j][i]
                offsets[j] = (after * offsets[j] - projection * offsets[i]) // before
                slopes[j] = (after * slopes[j] - projection * slopes[i]) // before
                self.projection_terms += 2
        self.setup_work = (self.basis.rounds + self.basis.tests + self.basis.swaps
                           + self.basis.updates + self.basis.downdate_work + self.projection_terms + self.n)

    def radius_numerator(self, target):
        return self.n * self.span_denominator - (2 * target - self.total) ** 2

    def solve(self, target, canonical=False):
        coefficient = [0] * self.n
        work = SearchWork()
        best = None

        def visit(i, remaining):
            nonlocal best
            work.nodes += 1
            if remaining < 0:
                return False
            if i == -1:
                point = [0] * (self.n + 1)
                for value, row in zip(coefficient, self.basis.rows):
                    if value:
                        for j, entry in enumerate(row):
                            point[j] += value * entry
                        work.witness_terms += self.n + 1
                assert all(x in (0, 1) for x in point[:-1]) and point[-1] == target
                mask = 0
                for digit in point[:-1]:
                    mask = (mask << 1) | digit
                work.witness_terms += self.n + 1
                rank = (mask.bit_count(), mask)
                if best is None or rank < best:
                    best = rank
                return not canonical

            before, after, offset, slope, orthogonal = self.levels[i]
            denominator = 2 * after
            center = offset + target * slope
            for j, entry in enumerate(orthogonal, i + 1):
                center -= coefficient[j] * entry
            work.center_terms += 1 + len(orthogonal)
            scaled_remaining = before * remaining
            radius = isqrt(scaled_remaining)
            work.intervals += 1
            for value in range(-((radius - center) // denominator), (center + radius) // denominator + 1):
                coefficient[i] = value
                distance = denominator * value - center
                work.branches += 1
                if visit(i - 1, (scaled_remaining - distance * distance) // after):
                    return True
            return False

        visit(self.n - 1, self.radius_numerator(target))
        return (None if best is None else best[1]), work

    def check_collisions(self, node_limit):
        """Return a ternary relation, or certify its absence after a complete search."""
        coefficient = [0] * self.n
        nodes = 0
        complete = True

        def visit(i, remaining, zero_prefix):
            nonlocal nodes, complete
            if nodes == node_limit:
                complete = False
                return None
            nodes += 1
            if i == -1:
                if zero_prefix:
                    return None
                point = [sum(value * row[j] for value, row in zip(coefficient, self.basis.rows))
                         for j in range(self.n + 1)]
                if point[-1] == 0 and all(-1 <= x <= 1 for x in point[:-1]):
                    return point[:-1]
                return None

            before, after, _, _, orthogonal = self.levels[i]
            denominator = 2 * after
            center = -sum(coefficient[j] * entry for j, entry in enumerate(orthogonal, i + 1))
            scaled_remaining = before * remaining
            radius = isqrt(scaled_remaining)
            low = -((radius - center) // denominator)
            if zero_prefix:
                low = max(0, low)  # The negative of any relation is also a relation.
            for value in range(low, (center + radius) // denominator + 1):
                coefficient[i] = value
                distance = denominator * value - center
                found = visit(i - 1, (scaled_remaining - distance * distance) // after, zero_prefix and value == 0)
                if found is not None or not complete:
                    return found
            return None

        relation = visit(self.n - 1, 4 * self.n * self.span_denominator, True)
        return relation, complete, nodes


def audit():
    rng = Random(174012)
    tested = 0
    for n in range(1, 7):
        for repeat in range(9):
            weights = [rng.randint(1, 3 if repeat % 3 == 0 else 14) for _ in range(n)]
            if repeat % 3 == 1:
                weights[0] <<= 45
            sums = subset_sums(weights[::-1])
            masks = {}
            for mask, value in enumerate(sums):
                rank = (mask.bit_count(), mask)
                if value not in masks or rank < masks[value]:
                    masks[value] = rank
            lattice = PreparedLattice(weights)
            original = ReducedBasis(weights)
            audit_basis(lattice, original)
            collision, complete, _ = lattice.check_collisions(10000)
            assert complete and (collision is None) == (len(masks) == len(sums))
            if collision is not None:
                assert any(collision) and sum(w * x for w, x in zip(weights, collision)) == 0
            coarse = RankBudget(lattice.norms, 1)
            fine = RankBudget(lattice.norms, 4)
            targets = set(range(-1, min(70, sum(weights)) + 2))
            targets.update(sum(weights) - target for target in tuple(targets))
            targets.update(masks)
            for target in targets:
                exact, work = lattice.solve(target)
                assert (exact, work.nodes) == original.solve(target)
                canonical, exhaustive = lattice.solve(target, canonical=True)
                assert canonical == masks.get(target, (0, None))[1]
                radius, denominator = lattice.radius_numerator(target), lattice.span_denominator
                assert (exhaustive.nodes <= fine.bound(radius, denominator) <= coarse.bound(radius, denominator)
                        <= coarse.prefix_counts[-1] <= lattice.product_bound)
                tested += 1
            for _, adjacent, delta in VARIANTS[1:]:
                alternative = PreparedLattice(weights, adjacent, delta)
                budget = RankBudget(alternative.norms, 1)
                for target in targets:
                    mask, work = alternative.solve(target, canonical=True)
                    assert mask == masks.get(target, (0, None))[1]
                    assert work.nodes <= budget.bound(alternative.radius_numerator(target),
                                                      alternative.span_denominator)
                    tested += 1
    return tested


def audit_basis(lattice, original):
    basis = lattice.basis
    assert [[2 * value for value in row] for row in basis.rows] == original.rows
    assert lattice.norms == original.norm
    assert all(Fraction(value, basis.determinants[j + 1]) == original.mu[i][j]
               for i, row in enumerate(basis.projections) for j, value in enumerate(row))


def read_cases(path):
    data = path.read_bytes()
    encoding = "utf-16" if data.startswith((b"\xff\xfe", b"\xfe\xff")) else "utf-8-sig"
    return [json.loads(line) for line in data.decode(encoding).splitlines()]


def compare(cases, reference, prepared):
    for case in cases:
        if case["family"] not in ("uniform30", "uniform52"):
            continue
        original = case["weights"]
        order = list(range(1, len(original), 2)) + list(range(0, len(original), 2))
        weights = [original[i] for i in order]
        fraction_basis = ReducedBasis(weights)
        sums = subset_sums(weights[::-1])
        ordered = sorted(sums)
        assert all(a < b for a, b in zip(ordered, ordered[1:]))
        queries = []
        for query in case["queries"]:
            target, raw = query["target"], query["mask"]
            expected = None
            if raw is not None:
                expected = 0
                for j in order:
                    expected = (expected << 1) | ((raw >> (len(order) - 1 - j)) & 1)
            index = bisect_left(ordered, target)
            assert (index < len(ordered) and ordered[index] == target) == (expected is not None)
            if expected is None:
                assert index > 0 and ordered[index - 1] == target - 1
            else:
                assert sums[expected] == target
            key = (case["family"], case["rep"], target)
            reference_mask, factored_setup, factored_search = reference[key]
            prepared_mask, prepared_setup, prepared_search = prepared[key]
            assert reference_mask == expected == prepared_mask
            queries.append((target, expected, (factored_setup, factored_search), (prepared_setup, prepared_search)))

        for name, adjacent, delta in VARIANTS:
            lattice = PreparedLattice(weights, adjacent, delta)
            if not adjacent:
                audit_basis(lattice, fraction_basis)
            coarse = RankBudget(lattice.norms, 1)
            fine = RankBudget(lattice.norms, 4)
            for i, (target, expected, cold, warm) in enumerate(queries):
                mask, work = lattice.solve(target)
                radius, denominator = lattice.radius_numerator(target), lattice.span_denominator
                coarse_bound = coarse.bound(radius, denominator)
                fine_bound = fine.bound(radius, denominator)
                if not adjacent:
                    assert (mask, work.nodes) == fraction_basis.solve(target)
                assert mask == expected
                assert work.nodes <= fine_bound <= coarse_bound <= lattice.product_bound
                yield dict(width=case["family"], rep=case["rep"], n=len(weights), method=name, target=target,
                           yes=int(mask is not None), mask=mask, factored_setup=cold[0], factored_search=cold[1],
                           prepared_factored_setup=warm[0], prepared_factored_search=warm[1],
                           product_bound=lattice.product_bound, input_rank_bound=coarse.prefix_counts[-1],
                           fine_input_rank_bound=fine.prefix_counts[-1], target_rank_bound=coarse_bound,
                           fine_target_rank_bound=fine_bound, nodes=work.nodes, center_terms=work.center_terms,
                           intervals=work.intervals, branches=work.branches, witness_terms=work.witness_terms,
                           lattice_search=work.total, lll_rounds=lattice.basis.rounds, lll_tests=lattice.basis.tests,
                           lll_swaps=lattice.basis.swaps, lll_updates=lattice.basis.updates,
                           original_lll_integer_updates=fraction_basis.integer_updates,
                           original_lll_rational_updates=fraction_basis.rational_updates,
                           affine_terms=lattice.projection_terms, lattice_setup=lattice.setup_work if i == 0 else 0,
                           rank_setup=coarse.work if i == 0 else 0, fine_rank_setup=fine.work if i == 0 else 0,
                           max_determinant_bits=lattice.max_determinant_bits)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixture", type=Path)
    parser.add_argument("cold_reference", type=Path)
    parser.add_argument("warm_reference", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    print(f"Audit: {audit()} exact and canonical queries")
    def read_reference(path, setup_key, search_key, workload=None):
        with path.open(encoding="utf-8-sig", newline="") as incoming:
            return {(row["width"], int(row["rep"]), int(row["target"])):
                    (int(row["mask"]) if row["mask"] else None, int(row[setup_key]), int(row[search_key]))
                    for row in csv.DictReader(incoming, delimiter="\t")
                    if row["method"] == "factored-MITM" and (workload is None or row["workload"] == workload)}

    cold = read_reference(args.cold_reference, "setup", "search")
    warm = read_reference(args.warm_reference, "initialSetup", "otherSearch", "mixed")
    rows = list(compare(read_cases(args.fixture), cold, warm))
    with args.output.open("w", encoding="utf-8", newline="") as outgoing:
        writer = csv.DictWriter(outgoing, rows[0].keys(), delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    print(f"Matched {len(rows)} method-target pairs")


if __name__ == "__main__":
    main()
