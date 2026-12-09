"""Local unimodular basis changes with charge-distribution comparisons."""

from collections import Counter
from dataclasses import dataclass
from math import gcd, isqrt


@dataclass
class OrderWork:
    setup: int = 0
    proposals: int = 0
    accepted: int = 0


def bezout(a, b):
    r, s, old_r, old_s = 0, 1, 1, 0
    divisions = 0
    while b:
        q, residue = divmod(a, b)
        a, b = b, residue
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
        divisions += 1
    if a < 0:
        return -a, -old_r, -old_s, divisions
    return a, old_r, old_s, divisions


def pair_gram(basis, i):
    lower, middle, upper = basis.determinants[i:i + 3]
    cross = basis.projections[i + 1][i]
    other = (lower * upper + cross * cross) // middle
    return lower, middle, upper, cross, other


def apply_pair(basis, i, row_change, gram, new_middle):
    a, b, c, d = row_change
    lower, middle, upper, cross, other = gram
    assert abs(a * d - b * c) == 1
    new_cross = a * c * middle + (a * d + b * c) * cross + b * d * other
    left, right = basis.rows[i:i + 2]
    basis.rows[i] = [a * x + b * y for x, y in zip(left, right)]
    basis.rows[i + 1] = [c * x + d * y for x, y in zip(left, right)]
    projection = basis.projections
    for j in range(i):
        left, right = projection[i][j], projection[i + 1][j]
        projection[i][j] = a * left + b * right
        projection[i + 1][j] = c * left + d * right
    projection[i + 1][i] = new_cross
    for j in range(i + 2, len(projection)):
        left = projection[j][i]
        right = (lower * projection[j][i + 1] + cross * left) // middle
        first = a * left + b * right
        second = c * left + d * right
        projection[j][i] = first
        projection[j][i + 1] = (new_middle * second - new_cross * first) // lower
    basis.determinants[i + 1] = new_middle
    basis.updates += 2 * len(basis.rows[i]) + 2 * i + 3 * (len(projection) - i - 2) + 2


def rank_charges(left, right, cap, n, granularity):
    max_rank = isqrt(n * left // right)
    if cap is not None:
        max_rank = min(cap, max_rank)
    if max_rank > 4 * n * granularity:
        return None
    return [4 * granularity * right * rank * rank // left for rank in range(max_rank + 1)]


def cap_min(old, value):
    return value if old is None else min(old, value)


def evaluate(basis, i, available, change, gram, n, granularity, work):
    a, b, c, d = change
    lower, middle, upper, cross, other = gram
    new_middle = a * a * middle + 2 * a * b * cross + b * b * other
    rows = basis.rows
    first = second = None
    for j in available:
        x, y = rows[i][j], rows[i + 1][j]
        left = a * x + b * y
        if left and i:
            first = cap_min(first, 1 // abs(left))
        elif not left:
            right = c * x + d * y
            if right:
                second = cap_min(second, 1 // abs(right))
    work.setup += len(available) + 1

    x = rank_charges(lower, new_middle, first, n, granularity)
    y = rank_charges(new_middle, upper, second, n, granularity)
    if x is None or y is None:
        return None
    budget = 4 * n * granularity
    both = []
    for cost in x:
        for tail in y:
            work.setup += 1
            if cost + tail > budget:
                break
            both.append(cost + tail)
    # Sorted costs allow a pointwise cumulative dominance test against the incumbent.
    both.sort()
    work.setup += len(x) + len(y) + len(both) * max(1, len(both).bit_length())
    score = sum((budget + 1 - cost) ** 2 for cost in both) + sum((budget + 1 - cost) ** 2 for cost in y)
    work.setup += len(both) + len(y)
    return new_middle, both, y, score


def dominates(prior, candidate, work):
    _, previous, previous_tail, _ = prior
    _, following, following_tail, _ = candidate
    if previous == following and previous_tail == following_tail:
        work.setup += len(previous) + len(previous_tail)
        return False
    for old, new in ((previous, following), (previous_tail, following_tail)):
        if len(new) > len(old):
            return False
        for earlier, later in zip(old, new):
            work.setup += 1
            if later < earlier:
                return False
    return True


def reorder_basis(basis, mode):
    n = len(basis.rows)
    available = list(range(n))
    work = OrderWork()
    kernel_order = basis.rows[-1][-1] and all(not row[-1] for row in basis.rows[:-1])
    for i in range(n - 1):
        if kernel_order and i == n - 2:
            # Respect the target direction of a kernel-ordered basis.
            break
        gram = pair_gram(basis, i)
        _, middle, _, cross, other = gram
        rows = basis.rows
        annihilators = Counter()
        for j in available:
            x, y = rows[i][j], rows[i + 1][j]
            if x and y:
                divisor = gcd(x, y)
                sign = 1 if y > 0 else -1
                annihilators[(sign * y // divisor, -sign * x // divisor)] += 1
        work.setup += len(available) + len(annihilators) * max(1, len(annihilators).bit_length())
        first_rows = [(0, 1), (1, 1), (1, -1)]
        preferred = sorted(annihilators, key=lambda plan: (-annihilators[plan], sum(map(abs, plan)), plan))
        for first in preferred[:2]:
            if first not in first_rows and max(map(abs, first)) <= 4:
                first_rows.append(first)

        identity = (1, 0, 0, 1)
        best = identity
        incumbent = evaluate(basis, i, available, identity, gram, n, 4, work)
        for a, b in first_rows:
            if incumbent is None:
                break
            divisor, u, v, divisions = bezout(a, b)
            assert divisor == 1
            c, d = -v, u
            new_middle = a * a * middle + 2 * a * b * cross + b * b * other
            join = a * c * middle + (a * d + b * c) * cross + b * d * other
            offset = (2 * join + new_middle) // (2 * new_middle)
            change = (a, b, c - offset * a, d - offset * b)
            work.proposals += 1
            work.setup += divisions + 1
            candidate = evaluate(basis, i, available, change, gram, n, 4, work)
            if candidate is None:
                continue
            if (mode == "dominance" and dominates(incumbent, candidate, work)
                    or mode == "score" and candidate[-1] < incumbent[-1]):
                best, incumbent = change, candidate
        if best != identity:
            apply_pair(basis, i, best, gram, incumbent[0])
            work.accepted += 1
        work.setup += len(available)
        available = [j for j in available if not rows[i][j]]
    return work
