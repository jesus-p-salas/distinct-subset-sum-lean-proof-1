"""Exact lattice enumeration with target-plane and binary-coordinate bounds."""

import argparse
import csv
from dataclasses import dataclass, field
from math import isqrt
from pathlib import Path
from random import Random

from entropy_blocks import subset_sums
from lattice_budget import PreparedLattice, RankBudget, SearchWork, read_cases


@dataclass
class CoefficientCut:
    height: int
    prefixes: list = field(default_factory=list)
    anchor: list | None = None


@dataclass
class CubeWork(SearchWork):
    plane_tests: int = 0
    plane_updates: int = 0
    bit_tests: int = 0
    bit_terms: int = 0
    plane_rejections: int = 0
    bit_rejections: int = 0
    tail_visits: int = 0
    tail_forms: int = 0
    tail_terms: int = 0
    tail_words: int = 0
    form_tests: int = 0
    form_terms: int = 0
    form_candidates: int = 0
    form_rejections: int = 0
    zero_updates: int = 0
    zero_rejections: int = 0
    box_tests: int = 0
    box_roots_saved: int = 0
    box_steps: int = 0
    dual_tests: int = 0
    dual_terms: int = 0
    dual_rejections: int = 0
    zone_tests: int = 0
    zone_terms: int = 0
    zone_rejections: int = 0
    sparse_updates: int = 0
    anchor_work: int = 0
    syndrome_tests: int = 0
    syndrome_rejections: int = 0
    completion_checks: int = 0
    completion_rejections: int = 0
    rounding_checks: int = 0
    rounding_terms: int = 0
    rounding_candidates: int = 0
    rounding_closed: int = 0
    rounding_aborted: int = 0
    rounding_splits: int = 0
    rounding_probes: int = 0
    cut_terms: int = 0
    slice_checks: int = 0
    slice_terms: int = 0
    slice_pairs: int = 0
    slice_forced: int = 0
    slice_rejected: int = 0
    slice_solved: int = 0
    slice_children: int = 0
    parity_terms: int = 0
    parity_queries: int = 0
    parity_hits: int = 0
    parity_records: int = 0
    parity_probes: int = 0
    parity_group_hits: int = 0
    parity_groups: int = 0
    parity_edges: int = 0
    lift_terms: int = 0
    lift_queries: int = 0
    lift_blocks: int = 0
    lift_empty: int = 0
    lift_candidates: int = 0
    lift_matches: int = 0
    lift_closed: int = 0
    lift_aborted: int = 0
    lift_eliminated: int = 0
    depth_visits: list | None = None
    energy_frontiers: list | None = None
    energy_prefix_nodes: list | None = None

    @property
    def tail_work(self):
        return self.tail_visits + self.tail_forms + self.tail_terms + self.tail_words

    @property
    def total(self):
        return (super().total + self.plane_tests + self.plane_updates + self.bit_tests + self.bit_terms
                + self.tail_work + self.form_tests + self.form_terms + self.form_candidates + self.zero_updates
                + self.box_tests + self.box_steps + self.dual_tests + self.dual_terms
                + self.zone_tests + self.zone_terms + self.sparse_updates + self.anchor_work + self.syndrome_tests
                + self.completion_checks + self.rounding_checks + self.rounding_terms + self.rounding_candidates
                + self.rounding_splits + self.rounding_probes + self.cut_terms
                + self.slice_checks + self.slice_terms + self.slice_pairs
                + self.parity_terms + self.parity_queries + self.parity_records + self.parity_probes
                + self.lift_terms + self.lift_queries + self.lift_blocks + self.lift_candidates)


class CubeGate:
    def __init__(self, lattice, plane=False, revealed=False, tail=None, linear=None, box=None, dual=None, zone=None,
                 sparse=False, translate=False, syndrome=None, completion=None, rounding=None, sign_gate=None,
                 parity_tail=None):
        self.lattice = lattice
        self.plane = plane
        self.revealed = [[] for _ in range(lattice.n)]
        self.tail = tail
        self.linear = linear
        self.box = box
        self.dual = dual
        self.zone = zone
        self.sparse = sparse or translate
        self.translate = translate
        self.syndrome = syndrome
        self.completion = completion
        self.rounding = rounding
        self.sign_gate = sign_gate
        self.parity_tail = parity_tail
        if rounding is not None and not translate:
            raise ValueError("The rounded tail uses re-anchored binary search.")
        if sign_gate is not None and not translate:
            raise ValueError("The sign interval gate uses re-anchored binary search.")
        if parity_tail is not None and not translate:
            raise ValueError("The parity tail uses re-anchored binary search.")
        if self.translate and (tail is not None or linear is not None or dual is not None):
            raise ValueError("Target re-anchoring does not use a separate coefficient decoder.")
        self.setup = (tail.setup if tail is not None else 0) + (linear.setup if linear is not None else 0)
        if self.box is not None:
            self.setup += self.box.setup
        if self.dual is not None:
            self.setup += self.dual.setup
        if self.zone is not None:
            self.setup += self.zone.setup
        if self.syndrome is not None:
            self.setup += self.syndrome.setup
        if self.completion is not None:
            self.setup += self.completion.setup
        if rounding is not None:
            self.setup += rounding.setup
        if sign_gate is not None:
            self.setup += sign_gate.setup
        if parity_tail is not None:
            self.setup += parity_tail.setup

        if plane:
            projection = lattice.span_denominator - 1
            self.plane_levels = []
            for before, after, _, slope, _ in reversed(lattice.levels):
                axis = slope // 2
                lower_projection = (before * projection - axis * axis) // after
                self.plane_levels.append((projection, lower_projection, axis))
                projection = lower_projection
                self.setup += 1
            assert projection == 0
            self.plane_levels.reverse()

        if revealed:
            rows = lattice.basis.rows
            for j in range(lattice.n):
                self.setup += 1
                if rows[0][j]:
                    # At the leaf the sphere already ensures that this coordinate is binary.
                    continue
                tail = []
                first = None
                for i in range(1, lattice.n):
                    value = rows[i][j]
                    self.setup += 1
                    if value:
                        if first is None:
                            first = (i, value)
                        else:
                            tail.append((i, value))
                            self.setup += 1
                i, step = first
                self.revealed[i].append((step, tail, j))
                self.setup += 1
            for group in self.revealed:
                # If several bits become known, try the sparsest equation first.
                if len(group) > 1:
                    group.sort(key=lambda eq: len(eq[1]))
                    self.setup += len(group) ** 2  # Conservative comparison count.

    def rank_caps(self):
        result = []
        for i, equations in enumerate(self.revealed):
            capacities = [1 // abs(step) for step, _, _ in equations]
            if self.linear is not None:
                capacities.extend(form.capacity - 1 for form in self.linear.levels[i])
            if self.box is not None:
                capacities.append(self.box.axes[i].rank_cap)
            if self.zone is not None and self.zone.axes[i] is not None:
                capacities.append(self.zone.axes[i].rank_cap)
            result.append(min(capacities) if capacities else None)
        return result

    def solve(self, target, canonical=False, track_depth=False, required_size=None, energy_cuts=()):
        answer, _, work = self._search(target, canonical, False, None, track_depth=track_depth,
                                       required_size=required_size, energy_cuts=energy_cuts)
        return answer, work

    def check_collisions(self, node_limit, charge_zero=False, observe=None):
        return self._search(0, False, True, node_limit, charge_zero, observe_collision=observe)

    def collect_cut(self, target, height, canonical=False):
        if not self.translate or not 0 < height < self.lattice.n:
            raise ValueError("The coefficient cut needs a proper re-anchored prefix.")
        cut = CoefficientCut(height)
        answer, _, work = self._search(target, canonical, False, None, cut=cut)
        return answer, cut, work

    def _search(self, target, canonical, collision, node_limit, charge_zero=False, track_depth=False,
                required_size=None, energy_cuts=(), cut=None, observe_collision=None):
        lattice = self.lattice
        coefficient = [0] * lattice.n
        path_distances = [0] * lattice.n if self.zone is not None else None
        work = CubeWork()
        if track_depth:
            work.depth_visits = [0] * (lattice.n + 1)
        if energy_cuts:
            work.energy_frontiers = [0] * len(energy_cuts)
            work.energy_prefix_nodes = [0] * len(energy_cuts)
        best = None
        relation = None
        complete = True
        digits = (-1, 0, 1) if collision else (0, 1)
        if self.syndrome is not None and not collision:
            raise ValueError("Zero-syndrome bounds are for ternary collision searches.")
        if self.completion is not None and collision:
            raise ValueError("Completion-energy bounds require a binary query.")
        if self.rounding is not None and collision:
            raise ValueError("Rounded tails require a binary query.")
        if self.sign_gate is not None and collision:
            raise ValueError("Sign intervals require a binary query.")
        if self.parity_tail is not None and collision:
            raise ValueError("Parity tails require a binary query.")
        for gate in (self.tail, self.linear, self.box, self.dual, self.zone):
            if gate is not None and gate.digits != digits:
                raise ValueError("The prepared coordinate gate uses the wrong digit set.")

        root_remaining = 4 * lattice.n * lattice.span_denominator if collision else lattice.radius_numerator(target)
        nonzero = []
        anchor_point = None
        anchor_centers = None
        anchor = None
        rounding_cache = {} if self.rounding is not None else None
        sign_cache = {} if self.sign_gate is not None else None
        parity_cache = {} if self.parity_tail is not None else None
        if self.translate and not collision and root_remaining >= 0:
            anchor = [0] * lattice.n
            anchor_centers = [0] * lattice.n
            for i in reversed(range(lattice.n)):
                _, after, offset, slope, orthogonal = lattice.levels[i]
                center = offset + target * slope - sum(anchor[j] * entry for j, entry in enumerate(orthogonal, i + 1))
                value = (center + after) // (2 * after)
                anchor[i] = value
                anchor_centers[i] = center - 2 * after * value
                work.anchor_work += len(orthogonal) + 2
            anchor_point = [0] * (lattice.n + 1)
            for z, row in zip(anchor, lattice.basis.rows):
                work.anchor_work += 1
                if z:
                    anchor_point = [x + z * y for x, y in zip(anchor_point, row)]
                    work.anchor_work += len(row)
            if cut is not None:
                cut.anchor = anchor

        def accept(point):
            nonlocal best, relation
            if collision:
                if point[-1] == 0 and all(-1 <= x <= 1 for x in point[:-1]) and any(point[:-1]):
                    relation = point[:-1]
                    return observe_collision(relation) if observe_collision is not None else True
                return False

            assert all(x in (0, 1) for x in point[:-1]) and point[-1] == target
            mask = 0
            for digit in point[:-1]:
                mask = (mask << 1) | digit
            work.witness_terms += lattice.n + 1
            rank = (mask.bit_count(), mask)
            if required_size is not None and rank[0] != required_size:
                return False
            if best is None or rank < best:
                best = rank
            return not canonical

        def visit(i, remaining, last, zero_prefix=False, parity=0, observed_zeros=0, charged_zeros=0, cut_index=0):
            nonlocal complete
            if work.nodes == node_limit:
                complete = False
                return True
            work.nodes += 1
            if track_depth:
                work.depth_visits[lattice.n - 1 - i] += 1
            if remaining < 0:
                return False
            if cut is not None and i + 1 == cut.height:
                cut.prefixes.append(tuple((j, coefficient[j]) for j in nonzero))
                work.cut_terms += len(nonzero) + 1
                return False
            if cut_index < len(energy_cuts):
                divisor = lattice.basis.determinants[i + 1]
                spent = lattice.n * divisor - remaining
                while cut_index < len(energy_cuts):
                    numerator, denominator = energy_cuts[cut_index]
                    if denominator * spent < numerator * lattice.n * divisor:
                        break
                    work.energy_frontiers[cut_index] += 1
                    cut_index += 1
                for j in range(cut_index, len(energy_cuts)):
                    work.energy_prefix_nodes[j] += 1
            if self.completion is not None and i >= 0:
                work.completion_checks += 1
                if remaining > self.completion.limit[i]:
                    work.completion_rejections += 1
                    return False
            if self.rounding is not None:
                points = self.rounding.query(i + 1, remaining, coefficient, nonzero, anchor,
                                             rounding_cache, target, required_size, work)
                if points is not None:
                    for point in points:
                        if accept(point):
                            return True
                    return False
            if self.parity_tail is not None and i + 1 == self.parity_tail.height and required_size is None:
                points = self.parity_tail.query(nonzero, coefficient, anchor, parity_cache, target, work)
                for point in points:
                    if accept(point):
                        return True
                return False
            if self.tail is not None and i + 1 == self.tail.size:
                for point in self.tail.query(coefficient, target, work):
                    if accept(point):
                        return True
                return False
            if i == -1:
                if collision and zero_prefix:
                    return False
                point = anchor_point.copy() if anchor_point is not None else [0] * (lattice.n + 1)
                for value, row in zip(coefficient, lattice.basis.rows):
                    if value:
                        for j, entry in enumerate(row):
                            point[j] += value * entry
                        work.witness_terms += lattice.n + 1
                if collision:
                    work.witness_terms += lattice.n + 1
                return accept(point)

            before, after, offset, slope, orthogonal = lattice.levels[i]
            denominator = 2 * after
            center = 0 if collision else anchor_centers[i] if anchor_centers is not None else offset + target * slope
            if self.sparse:
                for j in nonzero:
                    center -= coefficient[j] * orthogonal[j - i - 1]
                work.center_terms += 1 + len(nonzero)
            else:
                for j, entry in enumerate(orthogonal, i + 1):
                    center -= coefficient[j] * entry
                work.center_terms += 1 + len(orthogonal)
            scaled_remaining = before * remaining
            axis_box = self.box.axes[i] if self.box is not None else None
            if axis_box is not None:
                work.box_tests += 1
            if axis_box is not None and axis_box.square <= scaled_remaining:
                radius = axis_box.radius
                work.box_roots_saved += 1
            else:
                radius = isqrt(scaled_remaining)
            work.intervals += 1
            low = -((radius - center) // denominator)
            if zero_prefix:
                low = max(0, low)
            high = (center + radius) // denominator
            if low > high:
                return False

            if self.zone is not None and self.zone.axes[i] is not None:
                original_width = high - low + 1
                low, high = self.zone.limit(i, path_distances, center, denominator, low, high, work)
                work.zone_rejections += original_width - max(0, high - low + 1)
                if low > high:
                    return False

            if self.dual is not None and not self.dual.possible(i, coefficient, remaining, work):
                return False

            if self.plane:
                projection, lower_projection, axis = self.plane_levels[i]
                work.plane_tests += 1
                if projection:
                    budget = remaining * projection - last * last
                    if budget < 0:
                        work.plane_rejections += high - low + 1
                        return False
                    limit = isqrt(after * lower_projection * budget)
                    new_low = max(low, -((limit + last * axis - projection * center)
                                         // (projection * denominator)))
                    new_high = min(high, (limit - last * axis + projection * center)
                                   // (projection * denominator))
                    work.plane_rejections += high - low + 1 - max(0, new_high - new_low + 1)
                    low, high = new_low, new_high
                    if low > high:
                        return False
                elif last:
                    work.plane_rejections += high - low + 1
                    return False

            step = 1
            if axis_box is not None and (axis_box.divisor > 1 or axis_box.period > 1):
                eta = (center - (0 if collision else offset)) // 2
                quotient, residue = divmod(eta, axis_box.divisor)
                work.box_steps += 1
                if residue:
                    return False
                step = axis_box.period
                if step > 1:
                    first = quotient * axis_box.inverse % step
                    low += (first - low) % step
                    work.box_steps += 1
            values = range(low, high + 1, step)
            zero_counts = None
            for step, tail, column in self.revealed[i]:
                work.bit_tests += 1
                work.bit_terms += len(tail)
                fixed = sum(coefficient[j] * entry for j, entry in tail)
                if anchor_point is not None:
                    fixed += anchor_point[column]
                    work.bit_terms += 1
                allowed = []
                for digit in digits:
                    value, remainder = divmod(digit - fixed, step)
                    if not remainder and value in values:
                        allowed.append(value)
                        if charge_zero and digit == 0:
                            if zero_counts is None:
                                zero_counts = {}
                            zero_counts[value] = zero_counts.get(value, 0) + 1
                            work.zero_updates += 1
                work.bit_rejections += len(values) - len(allowed)
                values = sorted(allowed)
                if not values:
                    return False

            if self.linear is not None:
                for form in self.linear.levels[i]:
                    fixed = sum(coefficient[j] * entry for j, entry in form.tail)
                    support = form.residue_table.get(fixed % abs(form.step), ())
                    work.form_tests += 1
                    work.form_terms += len(form.tail)
                    work.form_candidates += len(support)
                    accepted = [(digit - fixed) // form.step for digit in support]
                    accepted = sorted(value for value in accepted if value in values)
                    work.form_rejections += len(values) - len(accepted)
                    values = accepted
                    if not values:
                        return False

            if self.sign_gate is not None:
                values = self.sign_gate.filter(i, remaining, center, values, coefficient, nonzero,
                                               anchor, sign_cache, work)
            for value in values:
                coefficient[i] = value
                distance = denominator * value - center
                if path_distances is not None:
                    path_distances[i] = distance
                work.branches += 1
                available = scaled_remaining - distance * distance
                next_parity, next_observed, next_charged = parity, observed_zeros, charged_zeros
                if self.syndrome is not None:
                    depth = lattice.n - i
                    next_observed += zero_counts.get(value, 0) if zero_counts is not None else 0
                    lower = charged_zeros
                    if depth <= self.syndrome.depth:
                        next_parity |= (value & 1) << (depth - 1)
                        lower = self.syndrome.bound(depth, next_parity)
                        work.syndrome_tests += 1
                    next_charged = max(charged_zeros, next_observed, lower)
                    available -= 4 * before * after * (next_charged - charged_zeros)
                    if available < 0:
                        work.syndrome_rejections += 1
                        continue
                elif zero_counts is not None:
                    available -= 4 * before * after * zero_counts.get(value, 0)
                    work.zero_updates += 1
                    if available < 0:
                        work.zero_rejections += 1
                        continue
                next_last = 0
                if self.plane:
                    next_last = (before * last + axis * distance) // after
                    work.plane_updates += 1
                if self.sparse and value:
                    nonzero.append(i)
                    work.sparse_updates += 1
                answered = visit(i - 1, available // after, next_last, zero_prefix and value == 0,
                                 next_parity, next_observed, next_charged, cut_index)
                if self.sparse and value:
                    nonzero.pop()
                    work.sparse_updates += 1
                if answered:
                    return True
            return False

        if collision:
            visit(lattice.n - 1, root_remaining, 0, True)
            return relation, complete, work
        if anchor_point is not None and not canonical:
            work.anchor_work += lattice.n + 1
            if anchor_point[-1] == target and all(value in (0, 1) for value in anchor_point[:-1]):
                if accept(anchor_point):
                    return best[1], complete, work
        visit(lattice.n - 1, root_remaining, lattice.total - 2 * target)
        return (None if best is None else best[1]), complete, work


METHODS = (
    ("sphere", False, False),
    ("target-plane", True, False),
    ("revealed-bits", False, True),
    ("plane-and-bits", True, True),
)


def audit():
    rng = Random(261206)
    cases = 0
    for n in range(1, 8):
        for rep in range(12):
            largest = 4 if rep % 3 == 0 else 35
            weights = [rng.randrange(largest) for _ in range(n)]
            if rep % 3 == 1:
                weights[0] += 1 << 50
            lattice = PreparedLattice(weights, adjacent_first=True)
            oracle = {}
            brute = subset_sums(weights[::-1])
            for mask, target in enumerate(brute):
                order = (mask.bit_count(), mask)
                if target not in oracle or order < oracle[target]:
                    oracle[target] = order
            targets = set(range(-1, min(sum(weights) + 2, 70)))
            targets.update(oracle)
            targets.update(sum(weights) - target for target in tuple(targets))
            for _, plane, revealed in METHODS:
                gate = CubeGate(lattice, plane, revealed)
                relation, complete, _ = gate.check_collisions(100_000)
                assert complete and (relation is None) == (len(brute) == len(oracle))
                if relation is not None:
                    assert any(relation) and sum(w * x for w, x in zip(weights, relation)) == 0
                zero_relation, zero_complete, _ = gate.check_collisions(100_000, charge_zero=True)
                assert zero_complete and (zero_relation is None) == (len(brute) == len(oracle))
                for target in targets:
                    expected = oracle.get(target, (0, None))[1]
                    mask, _ = gate.solve(target, canonical=True)
                    assert mask == expected, (weights, target, plane, revealed)
                    cases += 1
    print(f"Matched {cases} brute-force canonical gate queries", flush=True)


def measure(cases, controls):
    for case in cases:
        weights = case["weights"]
        n = len(weights)
        bits, rep = case["bits"], case["rep"]
        lattice = PreparedLattice(weights, adjacent_first=True)
        for name, plane, revealed in METHODS:
            gate = CubeGate(lattice, plane, revealed)
            bound = RankBudget(lattice.norms, 4, gate.rank_caps())
            for index, query in enumerate(case["queries"]):
                target, expected = query["target"], query["mask"]
                key = (bits, n, rep, target)
                control = controls[key]
                assert (int(control["mask"]) if control["mask"] else None) == expected
                mask, work = gate.solve(target)
                assert mask == expected, (key, name)
                target_bound = bound.bound(lattice.radius_numerator(target), lattice.span_denominator)
                assert work.nodes <= target_bound <= int(control["target_bound"])
                if name == "sphere":
                    assert work.total == int(control["lattice_search"]) and work.nodes == int(control["nodes"])
                yield dict(bits=bits, n=n, rep=rep, method=name, target=target, yes=int(mask is not None),
                           mask=mask, input_status=control["input_status"], lattice_setup=lattice.setup_work,
                           gate_setup=gate.setup, batch_setup=(lattice.setup_work + gate.setup if index == 0 else 0),
                           search=work.total, nodes=work.nodes, plane_tests=work.plane_tests,
                           plane_updates=work.plane_updates, bit_tests=work.bit_tests, bit_terms=work.bit_terms,
                           plane_rejections=work.plane_rejections, bit_rejections=work.bit_rejections,
                           all_target_bound=bound.prefix_counts[-1], target_bound=target_bound,
                           rank_setup=bound.work if index == 0 else 0,
                           factored_cold_setup=control["factored_cold_setup"],
                           factored_batch_setup=control["factored_batch_setup"], factored_search=control["factored_search"])
        print(f"Matched {bits}-bit n={n} rep={rep}", flush=True)


def original_order(cases):
    for case in cases:
        if case["family"] not in ("uniform30", "uniform52"):
            continue
        weights = case["weights"]
        order = list(range(1, len(weights), 2)) + list(range(0, len(weights), 2))
        queries = []
        for query in case["queries"]:
            raw = query["mask"]
            mask = None
            if raw is not None:
                mask = 0
                for j in order:
                    mask = (mask << 1) | ((raw >> (len(order) - j - 1)) & 1)
            queries.append(dict(target=query["target"], mask=mask))
        yield dict(bits=int(case["family"].removeprefix("uniform")), rep=case["rep"],
                   weights=[weights[j] for j in order], queries=queries)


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
                row.update(bits=row["width"].removeprefix("uniform"), input_status="collision-free",
                           factored_cold_setup=row["factored_setup"], factored_batch_setup=row["prepared_factored_setup"],
                           factored_search=row["prepared_factored_search"], target_bound=row["fine_target_rank_bound"])
            controls[tuple(int(row[key]) for key in ("bits", "n", "rep", "target"))] = row
    cases = read_cases(args.fixture)
    rows = list(measure(original_order(cases) if args.original else cases, controls))
    with args.output.open("w", encoding="utf-8", newline="") as outgoing:
        writer = csv.DictWriter(outgoing, rows[0].keys(), delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


if __name__ == "__main__":
    main()
