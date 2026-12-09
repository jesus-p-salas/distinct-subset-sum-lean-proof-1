"""Deterministic decision experiments. Run against --entropy-inputs JSON lines."""
import csv
import json
import sys
from bisect import bisect_right
from fractions import Fraction as F
from functools import cmp_to_key
from itertools import product
from math import comb, isqrt
from pathlib import Path


def subset_sums(weights):
    sums = [0]
    for w in weights:
        sums += [s + w for s in sums]
    return sums


def extend(runs, w):
    # Merge sorted intervals and their translate, charging one visit per descriptor.
    i = j = 0
    out = []
    while min(i, j) < len(runs):
        if j == len(runs) or (i < len(runs) and runs[i][0] <= runs[j][0] + w):
            lo, hi = runs[i]
            i += 1
        else:
            lo, hi = runs[j]
            lo, hi = lo + w, hi + w
            j += 1
        if out and lo <= out[-1][1] + 1:
            out[-1] = (out[-1][0], max(hi, out[-1][1]))
        else:
            out.append((lo, hi))
    return out


def discover(weights):
    comparisons = 0

    def compare(i, j):
        nonlocal comparisons
        comparisons += 1
        return weights[i] - weights[j]

    order = sorted(range(len(weights)), key=cmp_to_key(compare))
    runs = [(0, 0)]
    best_k, best_runs = 0, runs
    visits = writes = 0
    best_score = 2 ** len(weights)
    for k, i in enumerate(order, 1):
        visits += 2 * len(runs)
        runs = extend(runs, weights[i])
        writes += len(runs)
        # Squared version of q * 2^((n-k)/2), including k=0 as fallback.
        score = len(runs) ** 2 * 2 ** (len(weights) - k)
        if score < best_score:
            best_k, best_runs, best_score = k, runs, score
        if len(runs) > 32:
            break
    removed = set(order[:best_k])
    outside = [w for i, w in enumerate(weights) if i not in removed]
    return best_k, best_runs, outside, comparisons, visits, writes


def sorted_sums(weights):
    # Explicit sorted sparse DP. Count shifted candidates and nonseed output writes.
    sums, shifts, writes = [0], 0, 0
    for w in weights:
        shifts += len(sums)
        i = j = 0
        merged = []
        while min(i, j) < len(sums):
            if j == len(sums) or (i < len(sums) and sums[i] <= sums[j] + w):
                value = sums[i]
                i += 1
            else:
                value = sums[j] + w
                j += 1
            if not merged or value != merged[-1]:
                merged.append(value)
        sums = merged
        writes += len(sums)
    return sums, shifts, writes


def outside_lists(weights):
    left, a, c = sorted_sums(weights[::2])
    right, b, d = sorted_sums(weights[1::2])
    return left, right, a + b, c + d


def interval_join(left, right, runs, t):
    probes = 0
    for lo, hi in runs:
        i, j = 0, len(right) - 1
        while i < len(left) and j >= 0:
            probes += 1
            s = left[i] + right[j]
            if s < t - hi:
                i += 1
            elif s > t - lo:
                j -= 1
            else:
                return True, probes
    return False, probes


class ReducedBasis:
    """Exact row LLL on (2 e_i, 2 w_i). Keep Gram-Schmidt data through each swap."""
    def __init__(self, weights):
        n = len(weights)
        self.rows = [[2 * int(i == j) for j in range(n)] + [2 * w]
                     for i, w in enumerate(weights)]
        self.mu = [[F(0)] * n for _ in weights]
        self.norm = []
        # Gram matrix is 4(I+ww^T). Its leading determinants telescope.
        leading = 1
        for j, w in enumerate(weights):
            following = leading + w * w
            self.norm.append(F(4 * following, leading))
            for i in range(j + 1, n):
                self.mu[i][j] = F(weights[i] * w, following)
            leading = following
        self.reductions = self.swaps = self.tests = 0
        self.rounds = self.integer_updates = self.rational_updates = 0
        self.rational_updates += n * (n + 1) // 2  # Initial norm and mu entries.
        mu, norm = self.mu, self.norm
        k = 1
        while k < n:
            for j in reversed(range(k)):
                self.rounds += 1
                q = round(mu[k][j])
                if q:
                    self.reductions += 1
                    self.integer_updates += n + 1
                    self.rational_updates += j + 1
                    self.rows[k] = [x - q * y for x, y in zip(self.rows[k], self.rows[j])]
                    for l in range(j):
                        mu[k][l] -= q * mu[j][l]
                    mu[k][j] -= q
            self.tests += 1
            a = mu[k][k - 1]
            if norm[k] >= (F(3, 4) - a * a) * norm[k - 1]:
                k += 1
                continue
            self.swaps += 1
            self.rational_updates += 3 + 2 * (n - k - 1)
            self.rows[k], self.rows[k - 1] = self.rows[k - 1], self.rows[k]
            for l in range(k - 1):
                mu[k][l], mu[k - 1][l] = mu[k - 1][l], mu[k][l]
            old = norm[k - 1]
            norm[k - 1] = norm[k] + a * a * old
            mu[k][k - 1] = a * old / norm[k - 1]
            norm[k] *= old / norm[k - 1]
            for i in range(k + 1, n):
                prev = mu[i][k]
                mu[i][k] = mu[i][k - 1] - a * prev
                mu[i][k - 1] = prev + mu[k][k - 1] * mu[i][k]
            k = max(1, k - 1)

    def node_bound(self):
        n = len(self.rows)
        level = total = 1
        for norm in reversed(self.norm):
            level *= 1 + isqrt(int(4 * n / norm))
            total += level
        return total

    def solve(self, target):
        n = len(self.rows)
        # y=(1,...,1,2t). Project onto the row span and charge the perpendicular part.
        center = []
        for i, row in enumerate(self.rows):
            inner = sum(row[:-1]) + 2 * target * row[-1]
            inner -= sum(self.mu[i][j] * center[j] * self.norm[j] for j in range(i))
            center.append(inner / self.norm[i])
        perpendicular = n + 4 * target * target - sum(c * c * d for c, d in zip(center, self.norm))
        assert perpendicular >= 0
        z = [0] * n
        nodes = 0

        def visit(i, budget):
            nonlocal nodes
            nodes += 1
            if budget < 0:
                return None
            if i < 0:
                point = [sum(v * row[j] for v, row in zip(z, self.rows)) for j in range(n + 1)]
                assert all(x in (0, 2) for x in point[:-1]) and point[-1] == 2 * target
                return sum((x // 2) << (n - j - 1) for j, x in enumerate(point[:-1]))
            c = center[i] - sum(z[j] * self.mu[j][i] for j in range(i + 1, n))
            # Integer arithmetic for |d*z-p| <= sqrt(d^2 * budget / norm[i]).
            p, d = c.as_integer_ratio()
            radius = isqrt(int(budget * d * d / self.norm[i]))
            for v in range(-((radius - p) // d), (p + radius) // d + 1):
                z[i] = v
                witness = visit(i - 1, budget - self.norm[i] * (v - c) ** 2)
                if witness is not None:
                    return witness
            return None

        mask = visit(n - 1, F(n) - perpendicular)
        return mask, nodes


def run(case):
    weights = case["weights"]
    n = len(weights)
    legacy = case["family"] == "legacy-wide"
    k, intervals, rest, sort_cmp, visits, descriptor_writes = discover(weights)
    left, right, shifts, writes = outside_lists(rest)
    a, b, base_shifts, base_writes = outside_lists(weights)
    basis = None if legacy else ReducedBasis(weights)
    if legacy:
        unique, min_gap = False, 0  # The legacy generator forces a duplicate.
        gap_ratio = None
    else:
        all_sums = sorted(subset_sums(weights))
        min_gap = min(b - a for a, b in zip(all_sums, all_sums[1:]))
        unique = min_gap > 0
        # Keep one orientation and an interior window of the positive imbalances.
        first = bisect_right(all_sums, sum(weights) // 2)
        size = len(all_sums) - first
        lo, hi = first + size // 10, first + 3 * size // 10
        ratios = []
        for i in range(lo + 1, hi - 1):
            g = all_sums[i] - all_sums[i - 1]
            h = all_sums[i + 1] - all_sums[i]
            if max(g, h):
                ratios.append(min(g, h) / max(g, h))
        gap_ratio = sum(ratios) / len(ratios) if ratios else None
        del all_sums
    bound = basis.node_bound() if basis else None
    for query in case["queries"]:
        t, expected = query["target"], query["mask"]
        found, probes = interval_join(left, right, intervals, t)
        control, base_probes = interval_join(a, b, [(0, 0)], t)
        assert found == control == (expected is not None)
        nodes = mask = None
        if basis:
            mask, nodes = basis.solve(t)
            assert nodes <= bound
            assert (mask is not None) == found
            if found:
                assert sum(w for j, w in enumerate(weights) if mask & (1 << (n-j-1))) == t
                assert not unique or mask == expected
        yield dict(family=case["family"], rep=case["rep"], n=n, target=t, yes=int(found),
                   layer=query["layer"], unique=int(unique), gap=min_gap, gap_ratio=gap_ratio,
                   B=comb(n//2, n//4), k=k, q=len(intervals), sort_cmp=sort_cmp,
                   discover_visits=visits, descriptor_writes=descriptor_writes,
                   shifts=shifts, prefix_writes=writes, probes=probes,
                   plain_shifts=base_shifts, plain_writes=base_writes, plain_probes=base_probes,
                   altea_steps=query["trials"], altea_records=query["records"],
                   lll_tests=basis.tests if basis else None, lll_swaps=basis.swaps if basis else None,
                   lll_reductions=basis.reductions if basis else None, lattice_nodes=nodes,
                   one_path=int(min(basis.norm) > 4*n) if basis else None, all_target_nodes=bound)


def self_test():
    arrays = queries = 0
    for n in range(1, 6):
        for weights in product(range(4), repeat=n):
            arrays += 1
            support = set(subset_sums(weights))
            k, runs, outside, *_ = discover(weights)
            left, right, *_ = outside_lists(outside)
            basis = ReducedBasis(weights)
            bound = basis.node_bound()
            for target in range(-1, sum(weights) + 2):
                queries += 1
                hit, _ = interval_join(left, right, runs, target)
                mask, nodes = basis.solve(target)
                assert hit == (target in support) == (mask is not None)
                assert nodes <= bound
                if mask is not None:
                    assert sum(w for j, w in enumerate(weights) if mask & (1 << (n-j-1))) == target
    print(f"Exact small audit: arrays={arrays} queries={queries} mismatches=0")


if __name__ == "__main__":
    if sys.argv[1:] == ["--self-test"]:
        self_test()
        sys.exit()
    raw = Path(sys.argv[1]).read_bytes()
    encoding = "utf-16" if raw.startswith(b"\xff\xfe") else "utf-8-sig"
    cases = [json.loads(line) for line in raw.decode(encoding).splitlines() if line.strip()]
    with Path(sys.argv[2]).open("w", newline="") as stream:
        writer = None
        for case in cases:
            for row in run(case):
                if writer is None:
                    writer = csv.DictWriter(stream, list(row), delimiter="\t")
                    writer.writeheader()
                writer.writerow(row)
