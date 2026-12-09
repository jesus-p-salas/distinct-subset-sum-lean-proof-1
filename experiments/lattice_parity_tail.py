"""Share exact binary completions between lattice slices with the same parity."""

import argparse
import csv
from dataclasses import dataclass
from functools import reduce
from math import isqrt
from operator import or_
from pathlib import Path
from random import Random

from entropy_blocks import subset_sums
from lattice_basis import prepare
from lattice_budget import read_cases
from lattice_cube import CubeGate, CubeWork, original_order
from lattice_reanchor import make_gate


def binary_span(rows):
    masks = [0]
    for row in rows:
        masks.extend([value ^ row for value in masks])
    return masks


def reduce_row(row, projection, pivots):
    terms = 1
    while row & projection:
        pivot = (row & projection).bit_length()
        basis_row = pivots.get(pivot)
        if basis_row is None:
            pivots[pivot] = row
            return True, row, terms
        row ^= basis_row
        terms += 1
    return False, row, terms


def split_space(rows, left_mask, right_mask):
    """Separate the directions invisible to each half and keep a common interface."""
    local = ([], [])
    setup = 0
    for opposite, invisible in zip((right_mask, left_mask), local):
        pivots = {}
        for row in rows:
            independent, reduced, terms = reduce_row(row, opposite, pivots)
            setup += terms
            if not independent:
                invisible.append(reduced)
    pivots = {}
    for row in (*local[0], *local[1]):
        independent, _, terms = reduce_row(row, left_mask | right_mask, pivots)
        assert independent
        setup += terms
    interface = []
    for row in rows:
        independent, _, terms = reduce_row(row, left_mask | right_mask, pivots)
        setup += terms
        if independent:
            interface.append(row)
    assert len(rows) == len(local[0]) + len(local[1]) + len(interface)
    if len(local[1]) < len(local[0]):
        return local[1], local[0], interface, right_mask, left_mask, setup
    return local[0], local[1], interface, left_mask, right_mask, setup


class MaskWeights:
    def __init__(self, weights):
        reversed_weights = weights[::-1]
        self.tables = [subset_sums(reversed_weights[start:start + 6])
                       for start in range(0, len(weights), 6)]
        self.setup = sum(2 * len(table) for table in self.tables)

    def total(self, mask):
        total = 0
        for table in self.tables:
            total += table[mask & (len(table) - 1)]
            mask >>= 6
        return total


@dataclass(frozen=True)
class Plan:
    left_mask: int
    right_mask: int
    left: list
    right: list
    interface: list


class HalfIndex:
    def __init__(self, local, mask, weights):
        self.active = reduce(or_, local, 0)
        self.fixed = mask ^ self.active
        self.pivots = {}
        self.weights = weights
        self.groups = {}
        self.fixed_sums = {}
        self.setup = len(local)
        for row in local:
            independent, _, terms = reduce_row(row, mask, self.pivots)
            assert independent
            self.setup += terms
        self.elimination = tuple((1 << (j - 1), self.pivots[j]) for j in sorted(self.pivots, reverse=True))
        self.setup += len(local) * max(1, len(local).bit_length())

    def normalize(self, offset, work):
        base = offset & (self.active | self.fixed)
        for bit, row in self.elimination:
            if bit & base:
                base ^= row
        work.parity_terms += len(self.elimination) + 1
        return base

    def lookup(self, offset, options, work, normalized=False):
        base = offset if normalized else self.normalize(offset, work)
        active = base & self.active
        fixed = base & self.fixed
        work.parity_terms += 3
        table = self.groups.get(active)
        if table is None:
            table = {}
            for vector in options:
                mask = active ^ vector
                prefer(table, self.weights.total(mask), mask)
            self.groups[active] = table
            work.parity_groups += 1
            work.parity_records += len(options)
            work.parity_terms += (1 + len(self.weights.tables)) * len(options) + 1
        else:
            work.parity_group_hits += 1
        if normalized:
            weight = self.fixed_sums.get(fixed)
            work.parity_terms += 1
            if weight is None:
                weight = self.weights.total(fixed)
                self.fixed_sums[fixed] = weight
                work.parity_terms += len(self.weights.tables) + 1
        else:
            weight = self.weights.total(fixed)
            work.parity_terms += len(self.weights.tables)
        return weight, fixed, table


def prefer(table, total, mask):
    old = table.get(total)
    if old is None or (mask.bit_count(), mask) < (old.bit_count(), old):
        table[total] = mask


class ParityTail:
    def __init__(self, lattice, height, targets, mode="scan"):
        self.height = height
        self.targets = set(targets)
        self.lattice = lattice
        self.mode = mode
        self.compile_bridge = mode == "compiled"
        self.rows = None
        self.weights = None
        self.setup = len(targets)
        self.cache = {}
        self.plan = None
        self.halves = None
        self.ranks = (height, 0, 0)
        self.peak_options = 0
        self.options = None
        self.n = lattice.n

    def prepare(self):
        lattice = self.lattice
        self.rows = tuple(sum((value & 1) << (self.n - j - 1) for j, value in enumerate(row[:-1]))
                          for row in lattice.basis.rows)
        self.weights = MaskWeights(lattice.weights)
        self.setup += self.n ** 2 + self.weights.setup
        if self.mode != "scan":
            self.plan = self.choose_plan(lattice.weights)
        if self.mode in ("shared", "compiled") and self.plan is not None:
            self.halves = (HalfIndex(self.plan.left, self.plan.left_mask, self.weights),
                           HalfIndex(self.plan.right, self.plan.right_mask, self.weights))
            self.setup += sum(half.setup for half in self.halves)

    def choose_plan(self, weights):
        n = len(weights)
        columns = [1 << j for j in range(n)]
        labels = [sum(bool(row & bit) << i for i, row in enumerate(self.rows[:self.height]))
                  for bit in columns]
        self.setup += n * self.height
        sorts = (columns, [columns[i] for i in sorted(range(n), key=lambda j: weights[-j - 1])],
                 [columns[i] for i in sorted(range(n), key=lambda j: (labels[j].bit_count(), labels[j]))],
                 [columns[i] for i in sorted(range(n), key=labels.__getitem__)])
        self.setup += 3 * n * max(1, n.bit_length())
        full = (1 << n) - 1
        tested = set()
        chunk_cost = len(self.weights.tables) + 1
        best = ((1 << self.height) * (chunk_cost + 1), None)
        for order in sorts:
            left = sum(order[:n // 2])
            self.setup += n // 2
            if min(left, full ^ left) in tested:
                continue
            tested.add(min(left, full ^ left))
            a, b, interface, left, right, setup = split_space(self.rows[:self.height], left, full ^ left)
            self.setup += setup
            score = (1 << len(interface)) * (1 + (1 << len(a)) * (chunk_cost + 1)
                                             + (1 << len(b)) * (chunk_cost + len(self.targets)))
            if score < best[0]:
                best = score, Plan(left, right, a, b, interface)
        if best[1] is not None:
            self.ranks = tuple(map(len, (best[1].left, best[1].right, best[1].interface)))
        return best[1]

    def build(self, work):
        if self.plan is None:
            self.options = (binary_span(self.rows[:self.height]),)
        else:
            interface = self.plan.interface
            if self.compile_bridge:
                left, right = self.halves
                interface = [left.normalize(row, work) | right.normalize(row, work) for row in interface]
                work.parity_terms += len(interface)
            self.options = tuple(binary_span(rows) for rows in (self.plan.left, self.plan.right, interface))
        # A generated span record has one XOR and one write, apart from its zero.
        work.parity_terms += sum(2 * len(group) - 1 for group in self.options)
        self.peak_options = sum(map(len, self.options))

    def scan(self, offset, work):
        matches = {}
        for vector in self.options[0]:
            mask = offset ^ vector
            total = self.weights.total(mask)
            if total in self.targets:
                prefer(matches, total, mask)
                work.parity_terms += 1
            work.parity_records += 1
        work.parity_terms += len(self.options[0]) * (len(self.weights.tables) + 1)
        return matches

    def join(self, offset, work):
        left, right, interface = self.options
        matches = {}
        chunk_cost = len(self.weights.tables) + 1
        for bridge in interface:
            base = offset ^ bridge
            first = {}
            left_base = base & self.plan.left_mask
            right_base = base & self.plan.right_mask
            work.parity_terms += 3
            for vector in left:
                mask = left_base ^ vector
                prefer(first, self.weights.total(mask), mask)
            for vector in right:
                mask = right_base ^ vector
                total = self.weights.total(mask)
                for target in self.targets:
                    other = first.get(target - total)
                    if other is not None:
                        prefer(matches, target, mask | other)
                        work.parity_terms += 1
            work.parity_terms += chunk_cost * (len(left) + len(right))
            work.parity_records += len(left) + len(right)
            work.parity_probes += len(right) * len(self.targets)
        return matches

    def shared_join(self, offset, target, work):
        left, right, interface = self.options
        a_index, b_index = self.halves
        if self.compile_bridge:
            offset = a_index.normalize(offset, work) | b_index.normalize(offset, work)
            work.parity_terms += 1
        answer = {}
        for bridge in interface:
            base = offset ^ bridge
            a, am, a_groups = a_index.lookup(base, left, work, self.compile_bridge)
            b, bm, b_groups = b_index.lookup(base, right, work, self.compile_bridge)
            remaining = target - a - b
            for total, mask in a_groups.items():
                other = b_groups.get(remaining - total)
                if other is not None:
                    prefer(answer, target, am | bm | mask | other)
                    work.parity_terms += 1
            work.parity_edges += 1
            work.parity_probes += len(a_groups)
            work.parity_terms += 3
        return answer.get(target)

    def query(self, nonzero, coefficient, anchor, scratch, target, work):
        if target not in self.targets:
            raise ValueError("An exact parity tail needs the full batch of targets when prepared.")
        if self.rows is None:
            self.prepare()
        if "base" not in scratch:
            scratch["base"] = sum((anchor[j] & 1) << j for j in range(self.height, self.n))
            work.parity_terms += self.n - self.height
        key = scratch["base"]
        for j in nonzero:
            key ^= (coefficient[j] & 1) << j
        work.parity_terms += len(nonzero)
        work.parity_queries += 1
        matches = self.cache.get(key)
        if matches is None or (self.halves is not None and target not in matches):
            offset = 0
            bits = key
            while bits:
                low = bits & -bits
                offset ^= self.rows[low.bit_length() - 1]
                bits ^= low
                work.parity_terms += 1
            if self.options is None:
                self.build(work)
            if self.halves is not None:
                if matches is None:
                    matches = {}
                matches[target] = self.shared_join(offset, target, work)
            else:
                matches = self.scan(offset, work) if self.plan is None else self.join(offset, work)
            self.cache[key] = matches
            work.parity_terms += 1
        else:
            work.parity_hits += 1
        answer = matches.get(target)
        work.parity_probes += 1
        if answer is not None:
            work.parity_terms += self.n
            yield [(answer >> j) & 1 for j in reversed(range(self.n))] + [target]


def make_tail(lattice, height, targets, mode):
    tail = ParityTail(lattice, height, targets, mode)
    return CubeGate(lattice, False, True, translate=True, parity_tail=tail)


def parity_separation(lattice, height, cap=50_000):
    """Check whether two feasible prefixes for one target can share parities."""
    top = lattice.n - 2  # The weight coefficient is the same for one target.
    determinants = lattice.basis.determinants
    if all(4 * determinants[i + 1] > lattice.n * determinants[i] for i in range(height, top + 1)):
        return "separated", top + 1 - height
    coefficient = [0] * lattice.n
    nonzero = []
    work = top + 1 - height
    nodes = 0

    def visit(i, remaining):
        nonlocal nodes, work
        nodes += 1
        work += 1
        if i < height:
            return "short-vector" if nonzero else None
        if nodes >= cap:
            return "unresolved"
        before, after, _, _, overlaps = lattice.levels[i]
        center = -sum(coefficient[j] * overlaps[j - i - 1] for j in nonzero)
        budget = before * remaining
        radius = isqrt(budget)
        denominator = 2 * after
        low = -((radius - center) // denominator)
        high = (radius + center) // denominator
        work += 2 + len(nonzero)
        if not nonzero:
            low = max(0, low)
        for value in range(low, high + 1):
            coefficient[i] = value
            if value:
                nonzero.append(i)
            rest = (budget - (denominator * value - center) ** 2) // after
            work += 1
            result = visit(i - 1, rest)
            if value:
                nonzero.pop()
            if result is not None:
                return result
        return None

    verdict = visit(top, lattice.n * determinants[top + 1])
    return verdict or "separated", work


def audit():
    rng = Random(418256)
    checked = factored = 0
    for n in range(3, 10):
        for rep in range(12):
            weights = [rng.randrange(1, 8 if rep % 3 == 0 else 59) for _ in range(n)]
            if rep % 3 == 1:
                weights[0] += 1 << 41
            sums = subset_sums(weights[::-1])
            exact = {}
            for mask, target in enumerate(sums):
                prefer(exact, target, mask)
            targets = sorted(set(rng.sample(sums, min(len(sums), 10))) | {-1, sum(weights) + 1})
            targets = sorted(set(targets) | {target + 1 for target in targets})
            scale, lattice, _, _, _ = prepare(weights, "kernel")
            scaled = [scale * target for target in targets]
            control = make_gate(lattice, "reanchored")
            for height in {1, n // 2, n - 1}:
                separated, _ = parity_separation(lattice, height)
                if separated == "separated":
                    for target in scaled:
                        _, cut, _ = control.collect_cut(target, height, canonical=True)
                        keys = [sum((value & 1) << j for j, value in prefix) for prefix in cut.prefixes]
                        assert len(set(keys)) == len(keys)
                for mode in ("scan", "split", "shared", "compiled"):
                    gate = make_tail(lattice, height, scaled, mode)
                    for t, target in zip(targets, scaled):
                        first, _ = gate.solve(target)
                        answer, _ = gate.solve(target, canonical=True)
                        assert answer == exact.get(t)
                        assert (first is None) == (t not in exact)
                        assert first is None or sums[first] == t
                        checked += 1
    for n in range(4, 19):
        full = (1 << n) - 1
        for rep in range(8):
            cut = rng.randrange(1, n)
            left = (1 << cut) - 1
            right = full ^ left
            rows = []
            pivots = {}
            for _ in range(10):
                row = rng.randrange(1 << n)
                valid, _, _ = reduce_row(row, full, pivots)
                if valid:
                    rows.append(row)
            a, b, interface, _, _, _ = split_space(rows, left, right)
            actual = [x ^ y ^ z for x in binary_span(a) for y in binary_span(b) for z in binary_span(interface)]
            assert sorted(actual) == sorted(binary_span(rows))
            factored += 1
    # Exercise the factored join with a bridge, two local components, and collisions in weight.
    weights = [1, 2, 3, 4, 1, 2, 3, 4]
    _, lattice, _, _, _ = prepare(weights, "kernel")
    weights = lattice.weights
    sums = subset_sums(weights[::-1])
    join = ParityTail(lattice, 4, range(sum(weights) + 1))
    join.prepare()
    join.plan = Plan(15, 240, [3, 12], [48, 192], [17])
    work = CubeWork()
    join.build(work)
    join.halves = HalfIndex([3, 12], 15, join.weights), HalfIndex([48, 192], 240, join.weights)
    compiled = ParityTail(lattice, 4, range(sum(weights) + 1), "compiled")
    compiled.rows = join.rows
    compiled.weights = join.weights
    compiled.plan = join.plan
    compiled.halves = join.halves
    compiled.build(work)
    for offset in range(1 << len(weights)):
        expected = {}
        for vector in binary_span([3, 12, 48, 192, 17]):
            mask = vector ^ offset
            prefer(expected, sums[mask], mask)
        assert join.join(offset, work) == expected
        for t in range(sum(weights) + 1):
            assert join.shared_join(offset, t, work) == expected.get(t)
            assert compiled.shared_join(offset, t, work) == expected.get(t)
        factored += 1
    print(f"Matched {checked} canonical brute-force queries and {factored} binary split and join checks.", flush=True)


def measure(cases, reference, heights, modes):
    for case in cases:
        weights = case["weights"]
        n, bits, rep = len(weights), case["bits"], case["rep"]
        scale, lattice, basis, _, setup = prepare(weights, "kernel")
        baseline = make_gate(lattice, "reanchored")
        setup += baseline.setup - basis.setup
        targets = [query["target"] for query in case["queries"]]
        scaled = [scale * target for target in targets]
        expected = [query["mask"] for query in case["queries"]]
        refs = [reference[bits, n, rep, t] for t in targets]
        assert expected == [int(row["mask"]) if row["mask"] else None for row in refs]
        factored = sum(int(row["factored_setup"]) + int(row["factored_search"]) for row in refs)
        for depth in heights:
            height = n // 2 if depth == 0 else depth
            if height >= n:
                continue
            separation, separation_work = parity_separation(lattice, height)
            for mode in modes:
                gate = make_tail(lattice, height, scaled, mode)
                tail = gate.parity_tail
                first = [gate.solve(target) for target in scaled]
                parity_setup = tail.setup
                ranks = tail.ranks
                actual = "unreached" if tail.options is None else "scan"
                if tail.plan:
                    actual = mode if tail.halves else "join"
                peak_options = tail.peak_options
                cache_keys = len(tail.cache)
                if tail.halves:
                    live_half_keys = sum(len(half.groups) for half in tail.halves)
                    live_half_records = sum(len(table) for half in tail.halves for table in half.groups.values())
                    live_fixed_keys = sum(len(half.fixed_sums) for half in tail.halves)
                    active_left, active_right = (half.active.bit_count() for half in tail.halves)
                    for half in tail.halves:
                        half.groups.clear()
                        half.fixed_sums.clear()
                else:
                    live_half_keys = live_half_records = live_fixed_keys = active_left = active_right = 0
                tail.cache.clear()
                tail.options = None
                canonical = [gate.solve(target, canonical=True) for target in scaled]
                assert [answer for answer, _ in first] == [answer for answer, _ in canonical] == expected
                work = [item for _, item in first]
                # Cache-bearing measurement charges a single build and only reuses genuinely reached keys.
                search = sum(item.total + int(scale != 1) for item in work)
                yield dict(bits=bits, n=n, rep=rep, height=height, mode=mode,
                           actual=actual, targets=len(targets),
                           rank_left=ranks[0], rank_right=ranks[1], interface_rank=ranks[2],
                           active_left=active_left, active_right=active_right,
                           setup=setup, parity_setup=parity_setup, search=search, total=setup + parity_setup + search,
                           nodes=sum(item.nodes for item in work),
                           canonical_nodes=sum(item.nodes for _, item in canonical),
                           keys=cache_keys, peak_options=peak_options, live_half_keys=live_half_keys,
                           live_half_records=live_half_records, live_fixed_keys=live_fixed_keys,
                           separation=separation, separation_work=separation_work,
                           reanchored=setup + sum(int(row["search"]) for row in refs),
                           reanchored_nodes=sum(int(row["nodes"]) for row in refs), factored=factored,
                           **{key: sum(getattr(item, key) for item in work) for key in
                              ("parity_terms", "parity_queries", "parity_hits", "parity_records", "parity_probes",
                               "parity_groups", "parity_group_hits", "parity_edges")})
        print(f"Matched {bits}-bit n={n} rep={rep}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixture", type=Path)
    parser.add_argument("reference", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--original", action="store_true")
    parser.add_argument("--heights", type=int, nargs="+", default=(4, 6, 8, 10))
    modes = ("scan", "split", "shared", "compiled")
    parser.add_argument("--modes", choices=modes, nargs="+", default=modes)
    args = parser.parse_args()
    audit()
    cases = read_cases(args.fixture)
    with args.reference.open(encoding="utf-8-sig", newline="") as incoming:
        reference = {tuple(int(row[key]) for key in ("bits", "n", "rep", "target")): row
                     for row in csv.DictReader(incoming, delimiter="\t")
                     if row["basis"] == "kernel" and row["method"] == "reanchored"}
    rows = list(measure(original_order(cases) if args.original else cases, reference, args.heights, args.modes))
    with args.output.open("w", encoding="utf-8", newline="") as outgoing:
        writer = csv.DictWriter(outgoing, rows[0].keys(), delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


if __name__ == "__main__":
    main()
