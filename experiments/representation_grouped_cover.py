"""Certify the same residue cover by grouping centres modulo translation."""

import argparse
import csv
from collections import Counter
from itertools import combinations
from math import comb, gcd, isqrt
from pathlib import Path
from random import Random

from entropy_blocks import subset_sums
from lattice_budget import read_cases
from lattice_cube import original_order
from lattice_parity_tail import prefer
from representation_cover import Work, choose_plan, greedy_residues, residue_cover, rotate_word


def group_choices(prefix, size, modulus, work):
    counts = Counter(min(value % modulus, -value % modulus) for value in prefix)
    work.supports += 3 * len(prefix)
    for residue, count in sorted(counts.items(), key=lambda row: (row[1], row[0])):
        maximum = min(size, count)
        if residue == -residue % modulus:
            # The sign of this residue never changes an increment.
            yield [(1 << count, [(i * residue % modulus,) for i in range(maximum + 1)])]
            work.supports += maximum + 1
            continue
        choices = []
        for positive in range(count + 1):
            steps = []
            for taken in range(maximum + 1):
                least = max(0, taken - (count - positive))
                most = min(taken, positive)
                offsets = {(taken - 2*k) * residue % modulus for k in range(least, most + 1)}
                steps.append(tuple(sorted(offsets)))
                work.supports += most - least + 2 + len(offsets) * max(1, len(offsets).bit_length())
            choices.append((comb(count, positive), steps))
        yield choices


def moment_normalize(support, modulus, work, address_masks, arithmetic):
    full = (1 << modulus) - 1
    words = (modulus + 63) // 64
    size = support.bit_count()
    if size == modulus:
        return support
    settings = arithmetic.get(size)
    if settings is None:
        divisor = gcd(size, modulus)
        period = modulus // divisor
        settings = divisor, period, pow(size // divisor, -1, period)
        arithmetic[size] = settings
        work.supports += 2 * modulus.bit_length()
    divisor, period, inverse = settings
    mass = sum((support & address).bit_count() << bit for bit, address in enumerate(address_masks))
    start = (-(mass // divisor) * inverse) % period
    work.supports += (3 * len(address_masks) + 4 * divisor) * words
    return min(rotate_word(support, a, modulus, full) for a in range(start, modulus, period))


def translated_shapes(prefix, size, modulus, work, max_classes, *, moments=False):
    """Weight every signed support by the number of original centres it represents."""
    full = (1 << modulus) - 1
    words = (modulus + 63) // 64
    families = tuple(group_choices(prefix, size, modulus, work))
    patterns = Counter()
    minimum = modulus
    representatives = 0

    def visit(i, levels, multiplicity):
        nonlocal minimum, representatives
        if i == len(families):
            support = levels[size]
            minimum = min(minimum, support.bit_count())
            work.supports += words + 1
            if max_classes is not None and max_classes * minimum < modulus:
                return False
            patterns[support] += multiplicity
            representatives += 1
            return True
        for count, steps in families[i]:
            extended = [0] * (size + 1)
            work.supports += size + 2
            for used, previous in enumerate(levels):
                if not previous:
                    continue
                for k, offsets in enumerate(steps[:size - used + 1]):
                    for offset in offsets:
                        extended[used + k] |= rotate_word(previous, offset, modulus, full)
                    work.supports += 1 + 5 * words * len(offsets)
            if not visit(i + 1, extended, multiplicity * count):
                return False
        return True

    if not visit(0, [1] + [0] * size, 1):
        return None
    if moments:
        address_masks = [sum(1 << r for r in range(modulus) if r & (1 << bit))
                         for bit in range((modulus - 1).bit_length())]
        work.supports += modulus * len(address_masks)
        arithmetic = {}
        normalized = Counter()
        for support, count in patterns.items():
            normalized[moment_normalize(support, modulus, work, address_masks, arithmetic)] += count
        return list(normalized.items()), minimum, representatives
    weighted = []
    while patterns:
        support, count = patterns.popitem()
        if support != full and patterns:
            rotated = rotate_word(support, 1, modulus, full)
            while rotated != support:
                count += patterns.pop(rotated, 0)
                rotated = rotate_word(rotated, 1, modulus, full)
                work.supports += 5 * words + 1
        weighted.append((support, count))
    assert sum(count for _, count in weighted) == 1 << len(prefix)
    return weighted, minimum, representatives


def grouped_cover(prefix, size, modulus, reflected, work, best_gain=False, max_classes=None, *, moments=False):
    assert not reflected  # The group counts already include both orientations.
    summary = translated_shapes(prefix, size, modulus, work, max_classes, moments=moments)
    if summary is None:
        return None
    weighted, minimum, representatives = summary
    selected = ((0,) if minimum == modulus else
                greedy_residues(weighted, modulus, minimum, work, best_gain, max_classes, grouped=True, fast=True))
    if selected is None:
        return None
    return selected, minimum, representatives


def moment_cover(*args):
    return grouped_cover(*args, moments=True)


def hybrid_cover(prefix, *args):
    if len(prefix) <= 4:
        return residue_cover(prefix, *args)
    return moment_cover(prefix, *args)


def audit_injective_shape_bound():
    checked = 0
    for n in range(3, 10):
        count = 1 << n
        p = next(value for value in range(count + 1, 2 * count)
                 if all(value % div for div in range(2, isqrt(value) + 1)))
        for j in range(1, n // 2 + 1):
            differences = [sum(1 << i for i in items) for items in combinations(range(n), j)]
            inverse = pow(len(differences), -1, p)
            seen = {}
            for center in range(count):
                sphere = [center ^ flip for flip in differences]
                mean = sum(sphere) * inverse % p
                normalized = tuple(sorted((x - mean) % p for x in sphere))
                earlier = seen.setdefault(normalized, center)
                assert earlier in (center, count - 1 - center)
                checked += 1
    return checked


def audit():
    rng = Random(11793)
    shapes = 0
    for length in range(2, 10):
        for repeat in range(18):
            weights = [rng.randrange(-22, 22) for _ in range(length)]
            raw = subset_sums(weights[::-1])
            size = rng.randrange(1, length)
            changes = [sum(1 << i for i in group) for group in combinations(range(length), size)]
            for modulus in (4, 7, 8, 11, 16):
                exact = Counter()
                for center in range(1 << length):
                    values = {(-raw[center ^ change]) % modulus for change in changes}
                    w = sum(1 << residue for residue in values)
                    shape = min(rotate_word(w, r, modulus, (1 << modulus) - 1) for r in range(modulus))
                    exact[shape] += 1
                for moments in (False, True):
                    grouped, minimum, _ = translated_shapes(weights, size, modulus, Work(), None, moments=moments)
                    counts = Counter({min(rotate_word(w, r, modulus, (1 << modulus) - 1)
                                                 for r in range(modulus)): c for w, c in grouped})
                    assert len(counts) == len(grouped) and counts == exact
                    assert minimum == min(w.bit_count() for w in exact)
                for cap in (None, 1, 2):
                    direct = residue_cover(weights, size, modulus, False, Work(), True, cap)
                    pooled = grouped_cover(weights, size, modulus, False, Work(), True, cap)
                    if direct is None or pooled is None:
                        assert direct is None and pooled is None
                    else:
                        assert direct[:2] == pooled[:2]
                    shapes += 1
    solved = 0
    for n in range(5, 11):
        for _ in range(8):
            weights = [rng.randrange(-7, 58) for _ in range(n)]
            sums = subset_sums(weights[::-1])
            expected = {}
            for mask, value in enumerate(sums):
                prefer(expected, value, mask)
            targets = set(rng.sample(sums, 8))
            targets = sorted(targets | {target+1 for target in targets})
            for wider in (False, True):
                model = choose_plan(weights, min(7, n-1), len(targets), grouped_cover, wider=wider)
                actual, _ = model.solve_batch(targets, common=True)
                assert actual == [expected.get(target) for target in targets]
                solved += len(targets)
    injective = audit_injective_shape_bound()
    print(f"Matched {shapes} direct greedy cover controls and {solved} canonical brute-force queries. "
          f"Audited {injective} injective-prime sphere shapes.", flush=True)


def measure(cases, prior):
    for case in cases:
        weights = case["weights"]
        bits, n, rep = case["bits"], len(weights), case["rep"]
        length = max(2, 109747*n // 500000)
        targets = [query["target"] for query in case["queries"]]
        expected = [query["mask"] for query in case["queries"]]
        control = prior[bits, n, rep]
        expected_count = control["targets"]
        assert int(expected_count) == len(targets)
        for mode, builder, wider in (("grouped", grouped_cover, False), ("grouped-moment", moment_cover, False),
                                     ("hybrid", hybrid_cover, False), ("grouped-wide", moment_cover, True)):
            model = choose_plan(weights, length, len(targets), builder, wider=wider)
            answers, work = model.solve_batch(targets, common=True)
            assert answers == expected
            if not wider:
                assert (model.length, model.size, model.modulus, len(model.cover), work.total) == tuple(
                    int(control[key]) for key in ("prefix", "radius", "modulus", "classes", "search"))
            yield dict(bits=bits, n=n, rep=rep, mode=mode, targets=len(targets), prefix=model.length,
                       radius=model.size, modulus=model.modulus, classes=len(model.cover),
                       representatives=model.representatives, minimum=model.minimum, setup=model.setup.total,
                       supports=model.setup.supports, cover=model.setup.cover, search=work.total,
                       total=model.setup.total + work.total, left_records=work.left_records,
                       right_records=work.right_records, key_probes=work.key_probes,
                       direct_setup=control["setup"], direct_total=control["total"],
                       direct_supports=control["supports"], direct_cover=control["cover"],
                       factored=control["factored"], reanchored=control["reanchored"])
        print(f"Matched {bits}-bit n={n} rep={rep}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixture", type=Path)
    parser.add_argument("prior", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--original", action="store_true")
    args = parser.parse_args()
    audit()
    cases = read_cases(args.fixture)
    with args.prior.open(encoding="utf-8-sig", newline="") as incoming:
        prior = {tuple(int(row[key]) for key in ("bits", "n", "rep")): row
                 for row in csv.DictReader(incoming, delimiter="\t") if row["mode"] == "planned"}
    rows = list(measure(original_order(cases) if args.original else cases, prior))
    with args.output.open("w", encoding="utf-8", newline="") as outgoing:
        writer = csv.DictWriter(outgoing, rows[0].keys(), delimiter="\t")
        writer.writeheader()
        writer.writerows(rows)


if __name__ == "__main__":
    main()
