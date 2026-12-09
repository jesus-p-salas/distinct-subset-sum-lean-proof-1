"""Certify one modulus for every centre of a fixed Hamming layer."""

import argparse
import csv
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from math import comb, isqrt
from pathlib import Path
from random import Random

from entropy_blocks import subset_sums
from lattice_budget import read_cases
from lattice_cube import original_order
from representation_cover import RepresentationCover, Work, balance, log_interval, masks_of_size
from representation_grouped_cover import moment_cover


@dataclass
class ScoreWork:
    differences: int = 0
    tree_bits: int = 0
    power_bits: int = 0
    valuations: int = 0
    sieve_cells: int = 0

    @property
    def bits_proxy(self):
        return (self.tree_bits + self.power_bits + 63) // 64 + self.differences + self.valuations + self.sieve_cells


def sieve(lo, hi, work):
    prime = bytearray(b"\x01") * (hi + 1)
    prime[:2] = b"\x00\x00"
    work.sieve_cells += hi + 1
    for divisor in range(2, isqrt(hi) + 1):
        if prime[divisor]:
            count = (hi - divisor * divisor) // divisor + 1
            prime[divisor * divisor::divisor] = bytes(count)
            work.sieve_cells += count
    work.sieve_cells += hi - lo + 1
    return [value for value in range(lo, hi + 1) if prime[value]]


def product_tree(values, work):
    levels = [values]
    while len(values) > 1:
        following = []
        for i in range(0, len(values) - 1, 2):
            a, b = values[i:i + 2]
            work.tree_bits += a.bit_length() + b.bit_length()
            following.append(a * b)
        if len(values) & 1:
            following.append(values[-1])
        values = following
        levels.append(values)
    return levels


def all_remainders(value, moduli, work):
    if not moduli:
        return []
    tree = product_tree(moduli, work)
    root = tree[-1][0]
    work.tree_bits += value.bit_length() + root.bit_length()
    remainders = [value % root]
    for layer in reversed(tree[:-1]):
        following = []
        for i, modulus in enumerate(layer):
            parent = remainders[i // 2]
            work.tree_bits += parent.bit_length() + modulus.bit_length()
            following.append(parent % modulus)
        remainders = following
    return remainders


def difference_products(weights, radius, work):
    n = len(weights)
    zero_score = 0
    groups = []
    for count in range(2, 2 * min(radius, n - radius) + 1, 2):
        # A support and its opposite sign pattern contribute equally.
        weight = 2 * comb(n - count, radius - count // 2)
        values = Counter()
        for support in combinations(weights, count):
            signs = [support[0]]
            for item in support[1:]:
                signs = [v + item for v in signs] + [v - item for v in signs]
            values.update(map(abs, signs))
            work.differences += len(signs)
        zero_score += values.pop(0, 0) * weight
        values.pop(1, None)
        if not values:
            continue
        powers = []
        for value, repeats in values.items():
            work.power_bits += repeats * value.bit_length()
            powers.append(pow(value, repeats))
        groups.append((weight, product_tree(powers, work)[-1][0]))
    return groups, zero_score


def prime_scores(groups, primes, cap, work):
    """Return valuations clipped to cap+1, which suffices to reject a prime."""
    scores = dict.fromkeys(primes, 0)
    for weight, product in groups:
        active = [p for p in primes if scores[p] <= cap]
        exponent = cap // weight + 1
        moduli = []
        for p in active:
            work.power_bits += p.bit_length() * exponent
            moduli.append(pow(p, exponent))
        for p, residue in zip(active, all_remainders(product, moduli, work)):
            if residue == 0:
                scores[p] = cap + 1
                continue
            valuation = 0
            while residue % p == 0:
                residue //= p
                valuation += 1
            work.valuations += valuation + 1
            scores[p] = min(cap + 1, scores[p] + weight * valuation)
    return scores


def choose_prime(weights, radius, work):
    count = comb(len(weights), radius)
    groups, zero_score = difference_products(weights, radius, work)
    low = max(3, count)
    tried = 0
    while True:
        primes = sieve(low, 2 * low, work)
        tried += len(primes)
        scores = prime_scores(groups, primes, count, work)
        for p in primes:
            if scores[p] <= count:
                return p, scores[p], zero_score, tried
        low *= 2


def exact_supports(weights, radius, p):
    sums = subset_sums(weights[::-1])
    masks = masks_of_size(len(weights), radius)
    minimum = p
    collisions = 0
    exact_collisions = 0
    for center in range(len(sums)):
        sphere = [sums[center ^ change] for change in masks]
        counts = Counter(sphere)
        mod_counts = Counter(value % p for value in sphere)
        minimum = min(minimum, len(mod_counts))
        pairs = sum(k * (k - 1) for k in mod_counts.values())
        zeros = sum(k * (k - 1) for k in counts.values())
        collisions = max(collisions, pairs - zeros)
        exact_collisions = max(exact_collisions, zeros)
    return minimum, collisions, exact_collisions


def certify_exponent():
    s, prefix = Fraction(67, 250), Fraction(117709, 500000)
    first, second = log_interval(1 / s), log_interval(1 / (1 - s))
    ln2 = log_interval(Fraction(2))
    low = (s * first[0] + (1 - s) * second[0]) / ln2[1]
    high = (s * first[1] + (1 - s) * second[1]) / ln2[0]
    terms = ((1+high)*prefix, 2*high*prefix, Fraction(317, 200)*prefix,
             Fraction(1, 2) - (low-s)*prefix/2,
             Fraction(1, 4) + (high+s)*prefix/4,
             Fraction(1, 4) + (Fraction(1, 2)+3*s/4-low/4)*prefix)
    assert 3**200 < 2**317
    assert max(terms) < Fraction(432838, 10**6)
    eta = Fraction(1, 25)
    low_bin_terms = (terms[0]+eta, terms[1], terms[2], terms[3]+3*eta/2,
                     terms[4]+5*eta/4, terms[5]+5*eta/4)
    assert max(low_bin_terms) < Fraction(493, 1000)


def audit():
    certify_exponent()
    rng = Random(212196)
    checks = 0
    for n in range(3, 10):
        for rep in range(12):
            weights = [rng.randrange(-8, 17 if rep % 2 else 53) for _ in range(n)]
            radius = rng.randrange(1, n)
            cap = comb(n, radius)
            work = ScoreWork()
            groups, zero_score = difference_products(weights, radius, work)
            primes = (3, 5, 7, 11, 17, 31, 61)
            measured = prime_scores(groups, primes, cap, work)
            for p in primes:
                trial = 0
                for weight, product in groups:
                    while product % p == 0:
                        product //= p
                        trial += weight
                assert measured[p] == min(trial, cap + 1)
                minimum, modular, zeros = exact_supports(weights, radius, p)
                assert modular <= trial and zeros <= zero_score
                if trial <= cap and zero_score == 0:
                    assert 2 * minimum >= cap
                checks += 1
    print(f"Matched {checks} reference valuations and exhaustive sphere collision bounds.", flush=True)


def measure(cases):
    for case in cases:
        weights = case["weights"]
        n, bits, rep = len(weights), case["bits"], case["rep"]
        length = max(3, 117709*n // 500000)
        radius = max(1, (67*length+125)//250)
        count = comb(length, radius)
        prefix = weights[:length]
        work = ScoreWork()
        p, score, zero_score, tried = choose_prime(prefix, radius, work)
        minimum, collision, exact = exact_supports(prefix, radius, p)
        assert collision <= score and exact <= zero_score
        targets = [query["target"] for query in case["queries"]]
        cover_work = Work()
        cover = moment_cover(prefix, radius, p, False, cover_work, True)
        assert cover[1] == minimum
        extra = balance(n, length, radius, 2 * len(targets), cover_work)
        model = RepresentationCover(weights, length, radius, False, p, plan=(cover_work, cover, extra))
        answers, query_work = model.solve_batch(targets, common=True)
        assert answers == [query["mask"] for query in case["queries"]]
        yield dict(bits=bits, n=n, rep=rep, prefix=length, radius=radius, sphere=count, prime=p,
                   threshold=count, weighted_score=score, zero_score=zero_score,
                   actual_max_modular_collisions=collision, actual_max_exact_collisions=exact,
                   minimum_support=minimum, primes_in_pools=tried, cover_classes=len(cover[0]),
                   targets=len(targets), prime_work_proxy=work.bits_proxy, cover_and_lists=model.setup.total,
                   search_work=query_work.total, **vars(work))
        print(f"Certified {bits}-bit n={n} rep={rep}: p={p} score={score} support={minimum}/{count}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixture", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--original", action="store_true")
    args = parser.parse_args()
    audit()
    cases = read_cases(args.fixture)
    rows = list(measure(original_order(cases) if args.original else cases))
    with args.output.open("w", encoding="utf-8", newline="") as outgoing:
        writer = csv.DictWriter(outgoing, rows[0].keys(), delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


if __name__ == "__main__":
    main()
