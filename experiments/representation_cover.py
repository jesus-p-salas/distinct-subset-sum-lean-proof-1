"""Deterministic fixed-layer representations and exact keyed compatibility."""

import argparse
import csv
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from math import comb
from pathlib import Path
from random import Random

from entropy_blocks import subset_sums
from lattice_budget import read_cases
from lattice_cube import original_order
from lattice_parity_tail import prefer


@dataclass
class Work:
    supports: int = 0
    cover: int = 0
    halves: int = 0
    histogram: int = 0
    rotate: int = 0
    probes: int = 0
    left_records: int = 0
    right_records: int = 0
    key_probes: int = 0
    pairs: int = 0
    bin_setup: int = 0
    bin_cache: int = 0
    bin_probes: int = 0

    @property
    def total(self):
        return sum(vars(self).values())


def masks_of_size(n, size):
    return [sum(1 << j for j in group) for group in combinations(range(n), size)]


def rotate_word(word, shift, width, full):
    return ((word << shift) | (word >> (width - shift))) & full


def residue_cover(prefix, size, modulus, reflected, work, best_gain=False, max_classes=None):
    """Hit every translate of every Hamming layer, measuring the bitset search."""
    n = len(prefix)
    sums = subset_sums(prefix[::-1])
    directions = masks_of_size(n, size)
    work.supports += len(sums) + len(directions) * size
    symmetric_layer = 2 * size == n
    representatives = len(sums) // 2 if reflected or symmetric_layer else len(sums)
    supports = []
    words = (modulus + 63) // 64
    minimum = modulus
    for center in range(representatives):
        support = 0
        for change in directions:
            support |= 1 << (-sums[center ^ change] % modulus)
        supports.append(support)
        minimum = min(minimum, support.bit_count())
        work.supports += len(directions) * (words + 1) + 2 * words
        if max_classes is not None and max_classes * minimum < modulus:
            return None
    weighted = [(support, 1) for support in supports]
    selected = greedy_residues(weighted, modulus, minimum, work, best_gain, max_classes,
                               symmetric_cover=reflected and not symmetric_layer)
    if selected is None:
        return None
    return selected, minimum, representatives


def greedy_residues(supports, modulus, minimum, work, best_gain, max_classes, *,
                    symmetric_cover=False, grouped=False, fast=False):
    full = (1 << modulus) - 1
    words = (modulus + 63) // 64
    pending = [(support, full, count) for support, count in supports]
    remaining = modulus * sum(count for _, _, count in pending)
    selected = set()
    start = 0
    while remaining:
        gain_needed = (remaining * minimum + modulus - 1) // modulus
        best = None
        trials = 1 if fast and not symmetric_cover and not selected else modulus
        for trial in range(trials):
            residue = (start + trial) % modulus
            if residue in selected:
                continue
            hits = 0
            following = []
            opposite = -residue % modulus
            for support, uncovered, count in pending:
                covered = rotate_word(support, residue, modulus, full)
                if symmetric_cover and opposite != residue:
                    covered |= rotate_word(support, opposite, modulus, full)
                    work.cover += 5 * words
                uncovered &= ~covered
                hits += count * uncovered.bit_count()
                if uncovered:
                    following.append((support, uncovered, count))
                work.cover += 7 * words + int(grouped)
                if fast and best is not None and hits >= best[0]:
                    break
            else:
                if best is None or hits < best[0]:
                    best = hits, residue, opposite, following
                if (fast and hits == 0) or (not best_gain and remaining - hits >= gain_needed):
                    break
        if fast and max_classes is not None and best is not None:
            if (max_classes - len(selected)) * (remaining - best[0]) < remaining:
                return None
        if best is None or remaining - best[0] < gain_needed:
            raise AssertionError("A residue with at least the average gain must exist.")
        remaining, residue, opposite, pending = best
        selected.add(residue)
        if symmetric_cover:
            selected.add(opposite)
        start = (residue + modulus // 2 + 1) % modulus
        if max_classes is not None and len(selected) + bool(remaining) > max_classes:
            return None
    return tuple(sorted(selected))


def binary_entries(weights, positions, start, stop, work):
    records = [(0, 0)]
    for i in range(start, stop):
        bit = positions[i]
        records += [(total + weights[i], mask | bit) for total, mask in records]
    work.halves += len(records)
    return records


def binary_half(weights, positions, prefix, outside, work):
    a = binary_entries(weights, positions, *prefix, work)
    b = binary_entries(weights, positions, *outside, work)
    result = [(x + y, left | right) for x, left in a for y, right in b]
    work.halves += len(result)
    return result


def signed_half(weights, positions, prefix, outside, size, work, *, eligible=None, by_sign=False):
    levels = [[] for _ in range(size + 1)]
    levels[0].append((0, 0, 0))
    for i in range(*prefix):
        bit = positions[i]
        value = weights[i]
        for j in range(min(i - prefix[0] + 1, size), 0, -1):
            previous = levels[j - 1]
            levels[j].extend((total + value, plus | bit, minus) for total, plus, minus in previous)
            levels[j].extend((total - value, plus, minus | bit) for total, plus, minus in previous)
            work.halves += 2 * len(previous)
    if eligible is not None:
        work.halves += sum(map(len, levels))
        if by_sign:
            levels = [[row for row in level if (row[1], row[2]) in eligible] for level in levels]
        else:
            levels = [[row for row in level if (row[1] | row[2]) in eligible] for level in levels]
    outside_entries = binary_entries(weights, positions, *outside, work)
    result = [[(score + total, plus, minus, mask) for score, plus, minus in level
               for total, mask in outside_entries] for level in levels]
    work.halves += sum(map(len, result))
    return result


def histogram(records, modulus, work):
    result = [0] * modulus
    for key, *_ in records:
        result[key % modulus] += 1
    work.histogram += modulus + len(records)
    return result


def buckets(records, modulus, work):
    lists = [[] for _ in range(modulus)]
    for record in records:
        lists[record[0] % modulus].append(record)
    work.halves += modulus + len(records)
    return lists


def circular_convolve(a, b, work):
    n = len(a)
    width = max(1, ((sum(a) * sum(b)).bit_length() + 7) // 8)
    x = int.from_bytes(b"".join(value.to_bytes(width, "little") for value in a), "little")
    y = int.from_bytes(b"".join(value.to_bytes(width, "little") for value in b), "little")
    digits = (x * y).to_bytes(width * 2 * n, "little")
    result = [int.from_bytes(digits[i*width:(i+1)*width], "little")
              + int.from_bytes(digits[(i+n)*width:(i+n+1)*width], "little") for i in range(n)]
    # Charge schoolbook word products as an upper proxy for the exact packed multiplication.
    work.histogram += ((x.bit_length() + 63) // 64) * ((y.bit_length() + 63) // 64) + 5 * n
    return result


def balance(n, length, size, right_charge, work, supports=None):
    count = (comb(length, size) if supports is None else supports) << size
    return balance_records(n, length, count, right_charge, work)


def balance_records(n, length, count, right_charge, work):
    work.halves += n - length + 2
    return min(range(n - length + 1), key=lambda l: (1 << (length+l)) + (right_charge*count << (n-length-l)))


def pair_parts(head, tail, allowed, work, *, signed=False):
    if signed:
        def key(row):
            return row[1], row[2]

        def can_join(left, right):
            return (left[0] | right[0], left[1] | right[1]) in allowed
    else:
        def key(row):
            return row[1] | row[2]

        def can_join(left, right):
            return (left | right) in allowed

    left_pair = [row for row in head[2] if key(row) in allowed]
    right_pair = [row for row in tail[2] if key(row) in allowed]
    work.halves += len(head[2]) + len(tail[2])
    by_left = {}
    by_right = {}
    for rows, by_coordinate in ((head[1], by_left), (tail[1], by_right)):
        for row in rows:
            by_coordinate.setdefault(key(row), []).append(row)
        work.halves += len(rows)
    families = {}
    for bit, records in by_right.items():
        matching = tuple(left for left in by_left if can_join(left, bit))
        work.halves += len(by_left)
        if matching:
            families.setdefault(matching, []).extend(records)
            work.halves += len(records)
    yield left_pair, tail[0]
    for left, right in families.items():
        rows = [row for bit in left for row in by_left[bit]]
        work.halves += len(rows)
        yield rows, right
    yield head[0], right_pair


class RepresentationCover:
    def __init__(self, weights, length, size, reflected, modulus, best_gain=False, *, order=None, plan=None,
                 allowed_pairs=None, signed_pairs=None, histograms=None, project_signed_halves=False):
        self.modulus = modulus
        self.length = length
        self.size = size
        n = len(weights)
        if order is None:
            order = range(n)
        positions = [1 << (n - index - 1) for index in order]
        self.prefix_mask = sum(positions[:length])
        weights = [weights[index] for index in order]
        if plan is None:
            self.setup = Work()
            self.cover, self.minimum, self.representatives = residue_cover(weights[:length], size, modulus,
                                                                           reflected, self.setup, best_gain)
            extra = balance(n, length, size, 1, self.setup)
        else:
            self.setup, (self.cover, self.minimum, self.representatives), extra = plan
        self.setup.halves += 2 * n
        start = length + extra
        pa = (0, length // 2)
        pb = (length // 2, length)
        lmid = length + extra // 2
        rmid = start + (n - start) // 2
        a_head = binary_half(weights, positions, pa, (length, lmid), self.setup)
        self.a_tail = binary_half(weights, positions, pb, (lmid, start), self.setup)
        head_eligible, tail_eligible = None, None
        if project_signed_halves:
            first = sum(positions[:pa[1]])
            second = sum(positions[pb[0]:pb[1]])
            self.setup.halves += length
            if signed_pairs is not None:
                head_eligible = {(plus & first, minus & first) for plus, minus in signed_pairs}
                tail_eligible = {(plus & second, minus & second) for plus, minus in signed_pairs}
                self.setup.halves += 4 * len(signed_pairs)
            elif allowed_pairs is not None:
                head_eligible = {pair & first for pair in allowed_pairs}
                tail_eligible = {pair & second for pair in allowed_pairs}
                self.setup.halves += 2 * len(allowed_pairs)
        b_head = signed_half(weights, positions, pa, (start, rmid), size, self.setup,
                             eligible=head_eligible, by_sign=signed_pairs is not None)
        b_tail = signed_half(weights, positions, pb, (rmid, n), size, self.setup,
                             eligible=tail_eligible, by_sign=signed_pairs is not None)
        self.a_head = buckets(a_head, modulus, self.setup)
        if histograms is None:
            self.a_hist = circular_convolve(histogram(a_head, modulus, self.setup),
                                           histogram(self.a_tail, modulus, self.setup), self.setup)
            self.b_hist = [0] * modulus
        else:
            self.a_hist, self.b_hist = histograms
        self.b_parts = []
        if signed_pairs is not None:
            assert size == 2 and allowed_pairs is None
            parts = pair_parts(b_head, b_tail, signed_pairs, self.setup, signed=True)
        elif allowed_pairs is not None:
            assert size == 2
            parts = pair_parts(b_head, b_tail, allowed_pairs, self.setup)
        else:
            parts = zip(reversed(b_head), b_tail)
        for left, right in parts:
            self.b_parts.append((buckets(left, modulus, self.setup), right))
            if histograms is not None or not left or not right:
                continue
            hist = circular_convolve(histogram(left, modulus, self.setup),
                                     histogram(right, modulus, self.setup), self.setup)
            self.b_hist = [a + b for a, b in zip(self.b_hist, hist)]
            self.setup.histogram += modulus
        self.left_count = sum(self.a_hist)
        self.right_count = sum(self.b_hist)
        self.outside_left = extra

    def solve(self, target):
        work = Work()
        modulus = self.modulus
        rotation = min(range(self.modulus), key=lambda shift: sum(
            self.a_hist[(r + shift) % modulus] + self.b_hist[(target - r - shift) % modulus] for r in self.cover))
        work.rotate += self.modulus * len(self.cover)
        chosen = tuple((r + rotation) % modulus for r in self.cover)
        left = {}
        for score, tail in self.a_tail:
            for residue in chosen:
                work.probes += 1
                for total, head in self.a_head[(residue - score) % modulus]:
                    key = score + total
                    candidate = head | tail
                    left.setdefault(key, []).append(candidate)
                    work.left_records += 1
        answer = {}
        for heads, records in self.b_parts:
            for score, plus, minus, outside in records:
                for residue in chosen:
                    work.probes += 1
                    for total, p, q, bits in heads[(target - residue - score) % modulus]:
                        work.right_records += 1
                        work.key_probes += 1
                        matches = left.get(target - score - total, ())
                        wanted = q | minus
                        changed = p | plus | wanted
                        for candidate in matches:
                            work.pairs += 1
                            if candidate & changed == wanted:
                                prefer(answer, target, (candidate ^ changed) | bits | outside)
        assert work.left_records == sum(self.a_hist[r] for r in chosen)
        assert work.right_records == sum(self.b_hist[(target-r) % modulus] for r in chosen)
        return answer.get(target), work

    def solve_batch(self, targets, common, *, matcher=None):
        work = Work()
        modulus = self.modulus
        if common:
            prices = [self.a_hist[r] + sum(self.b_hist[(target-r) % modulus] for target in targets)
                      for r in range(self.modulus)]
            best = min(range(self.modulus), key=lambda shift: sum(prices[(r+shift) % modulus] for r in self.cover))
            rotations = [best] * len(targets)
            work.rotate += self.modulus * (len(self.cover) + len(targets))
        else:
            rotations = [min(range(self.modulus), key=lambda shift: sum(
                self.a_hist[(r+shift) % modulus] + self.b_hist[(target-r-shift) % modulus] for r in self.cover))
                         for target in targets]
            work.rotate += len(targets) * self.modulus * len(self.cover)
        schedule = {}
        for target, rotation in zip(targets, rotations):
            for selected in self.cover:
                residue = (selected + rotation) % modulus
                schedule.setdefault(residue, {}).setdefault((target-residue) % modulus, []).append(target)
        work.rotate += len(targets) * len(self.cover)
        answer = {}
        for residue, groups in schedule.items():
            left = {}
            for score, tail in self.a_tail:
                work.probes += 1
                for total, head in self.a_head[(residue-score) % modulus]:
                    left.setdefault(score+total, []).append(head | tail)
                    work.left_records += 1
            lookup = matcher(left, self.prefix_mask, work) if matcher is not None else None
            for right, group in groups.items():
                for heads, records in self.b_parts:
                    for score, plus, minus, outside in records:
                        work.probes += 1
                        for total, p, q, bits in heads[(right-score) % modulus]:
                            work.right_records += 1
                            wanted = q | minus
                            changed = p | plus | wanted
                            for target in group:
                                work.key_probes += 1
                                key = target-score-total
                                if lookup is not None:
                                    candidate = lookup(key, changed, wanted)
                                    if candidate is not None:
                                        prefer(answer, target, (candidate ^ changed) | bits | outside)
                                else:
                                    for candidate in left.get(key, ()):
                                        work.pairs += 1
                                        if candidate & changed == wanted:
                                            prefer(answer, target, (candidate ^ changed) | bits | outside)
        return [answer.get(target) for target in targets], work


def choose_plan(weights, length, queries, cover_builder=residue_cover, *, wider=False):
    n = len(weights)
    work = Work()
    best = None
    for m in sorted({length, max(2, length-1)}):
        radius = max(1, m // 3)
        extra = balance(n, m, radius, 2 * queries, work)
        raw = (1 << (m+extra)) + ((2 * queries * comb(m, radius)) << (radius+n-m-extra))
        exponents = {max(1, min(3, m-2)), max(1, min(4, m-2))}
        if wider:
            exponents.update(range(3, min(6, m) + 1))
        for exponent in sorted(exponents):
            modulus = 1 << exponent
            for start in range(0, n, max(1, n // 8)):
                maximum = None if best is None else (best[0] * modulus - 1) // raw
                work.supports += 1
                if maximum == 0:
                    break
                prefix = [weights[(start+i) % n] for i in range(m)]
                cover = cover_builder(prefix, radius, modulus, False, work, True, maximum)
                work.supports += m
                if cover is not None:
                    score = len(cover[0]) * raw // modulus
                    best = score, start, m, radius, modulus, cover, extra
    _, start, m, radius, modulus, cover, extra = best
    order = tuple(range(start, n)) + tuple(range(start))
    return RepresentationCover(weights, m, radius, False, modulus, order=order, plan=(work, cover, extra))


def log_interval(number):
    z = (number - 1) / (number + 1)
    terms = 48
    lower = 2 * sum(z**(2*j+1) / (2*j+1) for j in range(terms))
    upper = lower + 2 * z**(2*terms+1) / ((2*terms+1) * (1-z*z))
    return lower, upper


def certify_exponents():
    s, prefix = Fraction(451, 1000), Fraction(109747, 500000)
    a, b = log_interval(1 / s), log_interval(1 / (1-s))
    ln2 = log_interval(Fraction(2))
    lower = (s*a[0] + (1-s)*b[0]) / ln2[1]
    upper = (s*a[1] + (1-s)*b[1]) / ln2[0]
    terms = ((4-2*lower)*prefix, Fraction(1, 2) - (3*lower-s-2)*prefix/2,
             Fraction(1, 4)+(2+s/4-7*lower/4)*prefix,
             Fraction(1, 4)+(Fraction(5, 2)+3*s/4-9*lower/4)*prefix)
    assert max(terms) < Fraction(442035, 10**6)
    assert Fraction(993061, 10**6) < lower < upper < Fraction(993062, 10**6)
    assert max(terms[0] + Fraction(1, 25), terms[1] + Fraction(1, 20),
               terms[2] + Fraction(9, 200), terms[3] + Fraction(9, 200)) < Fraction(493, 1000)
    s, prefix = Fraction(46, 125), Fraction(26693, 125000)
    a, b = log_interval(1 / s), log_interval(1 / (1-s))
    lower = (s*a[0] + (1-s)*b[0]) / ln2[1]
    bounded_buckets = ((3-lower)*prefix, Fraction(1, 2) - (lower-s)*prefix/2,
                       Fraction(1, 4)+(1+s/4-3*lower/4)*prefix,
                       Fraction(1, 4)+(Fraction(3, 2)+3*s/4-5*lower/4)*prefix)
    assert max(bounded_buckets) < Fraction(437953, 10**6)
    rate = Fraction(24997, 100000)
    dl, dr, eps = Fraction(22604, 10**6), Fraction(477004, 10**6), Fraction(1, 10**9)
    xi = (Fraction(1, 2) - dl - dr) / 2
    difference = dr - dl
    assert 0 <= difference < Fraction(1, 2)
    assert (1-2*rate+2*difference*rate)/2 > rate
    assert (1-2*rate+(Fraction(3, 2)+difference)*rate)/2 < 1-2*rate
    assert 2*rate < Fraction(4999511, 10**7)
    assert Fraction(1, 2) - xi*rate + 2*eps*rate < Fraction(4999511, 10**7)
    assert max(rate, 2*rate, Fraction(317, 200)*rate, 1-3*rate, 3*rate/2,
               1-5*rate/2, 1-rate*(3-Fraction(317, 400)), rate*(1+Fraction(317, 400))) < Fraction(4999511, 10**7)


def audit():
    certify_exponents()
    rng = Random(55948)
    checked = covers = 0
    for n in range(4, 11):
        for rep in range(15):
            weights = [rng.randrange(-4, 8 if rep % 3 == 0 else 99) for _ in range(n)]
            sums = subset_sums(weights[::-1])
            exact = {}
            for mask, total in enumerate(sums):
                prefer(exact, total, mask)
            targets = set(rng.sample(sums, min(12, len(sums))))
            targets |= {t+1 for t in targets}
            length = 2 + rep % min(4, n-2)
            size = 1 + rep % (length-1)
            for reflected, exponent, greedy in ((False, length, False), (True, length, False),
                                                (False, max(1, length-2), True)):
                prepared = RepresentationCover(weights, length, size, reflected, 1 << exponent, greedy)
                prefix = subset_sums(weights[:length][::-1])
                for center in range(1 << length):
                    support = [prefix[i] for i in range(1 << length) if (center ^ i).bit_count() == size]
                    covered = {(r - value) % prepared.modulus for r in prepared.cover for value in support}
                    assert len(covered) == prepared.modulus
                    covers += 1
                for target in targets:
                    actual, _ = prepared.solve(target)
                    assert actual == exact.get(target), (weights, target, actual, exact.get(target))
                    checked += 1
                for common in (False, True):
                    ordered = sorted(targets)
                    actual, _ = prepared.solve_batch(ordered, common)
                    assert actual == [exact.get(target) for target in ordered]
                    checked += len(ordered)
            if rep % 3 == 0:
                ordered = sorted(targets)
                planned = choose_plan(weights, length, len(ordered))
                actual, _ = planned.solve_batch(ordered, common=True)
                assert actual == [exact.get(target) for target in ordered]
                checked += len(ordered)
    print(f"Matched {checked} canonical brute-force queries and certified {covers} full translate covers.", flush=True)


def measure(cases, control):
    for case in cases:
        weights = case["weights"]
        n, bits, rep = len(weights), case["bits"], case["rep"]
        length = max(2, 109747*n // 500000)
        size = max(1, (451*length + 500) // 1000)
        targets = [query["target"] for query in case["queries"]]
        expected = [query["mask"] for query in case["queries"]]
        refs = [control[bits, n, rep, target] for target in targets]
        factored = sum(int(row["factored_setup"]) + int(row["factored_search"]) for row in refs)
        reanchored = sum(int(row["setup"]) + int(row["search"]) for row in refs)
        assert expected == [int(row["mask"]) if row["mask"] else None for row in refs]
        base = dict(bits=bits, n=n, rep=rep, targets=len(targets), factored=factored, reanchored=reanchored)

        def measure_model(mode, model, schedule):
            answers, work = model.solve_batch(targets, common=schedule == "common")
            assert answers == expected
            search = work.total
            return dict(**base, mode=mode, schedule=schedule, prefix=model.length, radius=model.size,
                        modulus=model.modulus, minimum=model.minimum, classes=len(model.cover),
                        representatives=model.representatives, outside_left=model.outside_left,
                        left_unfiltered=model.left_count, right_unfiltered=model.right_count,
                        setup=model.setup.total, search=search, total=model.setup.total + search,
                        **{key: getattr(model.setup, key) for key in ("supports", "cover", "halves", "histogram")},
                        **{key: getattr(work, key) for key in
                           ("rotate", "probes", "left_records", "right_records", "key_probes", "pairs")})

        for mode, reflected, exponent, best_gain, radius in (
                ("ordinary", False, length, False, size),
                ("reflected", True, length, False, size),
                ("compact", False, max(1, length-2), True, size),
                ("near-third", False, length, True, max(1, (46*length + 62) // 125)),
                ("compact-third", False, max(1, length-2), True, max(1, (46*length + 62) // 125))):
            model = RepresentationCover(weights, length, radius, reflected, 1 << exponent, best_gain)
            schedules = ("separate", "common") if mode.startswith("compact") else ("common",)
            for schedule in schedules:
                yield measure_model(mode, model, schedule)
        yield measure_model("planned", choose_plan(weights, length, len(targets)), "common")
        print(f"Matched {bits}-bit n={n} rep={rep}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixture", type=Path)
    parser.add_argument("reference", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--original", action="store_true")
    args = parser.parse_args()
    audit()
    cases = read_cases(args.fixture)
    with args.reference.open(encoding="utf-8-sig", newline="") as incoming:
        reference = {tuple(int(row[key]) for key in ("bits", "n", "rep", "target")): row
                     for row in csv.DictReader(incoming, delimiter="\t")
                     if row["basis"] == "kernel" and row["method"] == "reanchored"}
    rows = list(measure(original_order(cases) if args.original else cases, reference))
    with args.output.open("w", encoding="utf-8", newline="") as outgoing:
        writer = csv.DictWriter(outgoing, rows[0].keys(), delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


if __name__ == "__main__":
    main()
