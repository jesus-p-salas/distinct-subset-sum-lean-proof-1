"""Generate fixed held-out cohorts and compare prepared lattice and factored MITM."""

import argparse
import csv
import json
from math import gcd
from pathlib import Path
from random import Random

from lattice_budget import PreparedLattice, RankBudget, read_cases


def generate(path):
    with path.open("w", encoding="utf-8", newline="\n") as fixture:
        for bits, sizes in ((52, (24, 28, 32)), (57, (24, 28, 32, 36))):
            for n in sizes:
                for rep in range(2):
                    rng = Random(261205 + 100 * n + rep)
                    weights = [rng.randrange(1 << (bits - 3), 1 << bits) for _ in range(n)]
                    assert gcd(*weights) == 1
                    queries = []
                    for _ in range(2):
                        ids = rng.sample(range(n // 2), n // 4) + rng.sample(range(n // 2, n), n // 4)
                        target = sum(weights[i] for i in ids)
                        mask = sum(1 << (n - i - 1) for i in ids)
                        queries.extend((dict(target=target, mask=mask), dict(target=target + 1, mask=None)))
                    fixture.write(json.dumps(dict(bits=bits, rep=rep, weights=weights, queries=queries)) + "\n")


def compare(cases, baseline, node_limit):
    for case in cases:
        weights = case["weights"]
        n = len(weights)
        bits, rep = case["bits"], case["rep"]
        lattice = PreparedLattice(weights, adjacent_first=True)
        relation, complete, collision_nodes = lattice.check_collisions(node_limit)
        if relation is not None:
            assert any(relation) and sum(x * w for x, w in zip(relation, weights)) == 0
        status = "collision" if relation is not None else "collision-free" if complete else "unresolved"
        budget = RankBudget(lattice.norms, 4)
        for index, query in enumerate(case["queries"]):
            target, expected = query["target"], query["mask"]
            control = baseline[(bits, n, rep, target)]
            assert (int(control["mask"]) if control["mask"] else None) == expected
            mask, work = lattice.solve(target)
            assert mask == expected
            target_bound = budget.bound(lattice.radius_numerator(target), lattice.span_denominator)
            assert work.nodes <= target_bound <= budget.prefix_counts[-1] <= lattice.product_bound
            yield dict(bits=bits, n=n, rep=rep, target=target, yes=int(mask is not None), mask=mask,
                       input_status=status, collision_audit_nodes=collision_nodes if index == 0 else 0,
                       lattice_cold_setup=lattice.setup_work,
                       lattice_batch_setup=lattice.setup_work if index == 0 else 0,
                       lattice_search=work.total, nodes=work.nodes, target_bound=target_bound,
                       all_target_bound=budget.prefix_counts[-1], rank_setup=budget.work if index == 0 else 0,
                       product_bound=lattice.product_bound, factored_cold_setup=control["setup"],
                       factored_batch_setup=control["setup"] if index == 0 else 0,
                       factored_search=control["search"], factored_probes=control["probes"],
                       max_determinant_bits=lattice.max_determinant_bits)
        print(f"{bits}-bit n={n} rep={rep}: {status}, {collision_nodes} classification nodes", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(dest="action", required=True)
    generator = actions.add_parser("generate")
    generator.add_argument("fixture", type=Path)
    runner = actions.add_parser("compare")
    runner.add_argument("fixture", type=Path)
    runner.add_argument("baseline", type=Path)
    runner.add_argument("output", type=Path)
    runner.add_argument("--collision-nodes", type=int, default=1000000)
    args = parser.parse_args()
    if args.action == "generate":
        generate(args.fixture)
        return
    with args.baseline.open(encoding="utf-8-sig", newline="") as incoming:
        baseline = {tuple(int(row[key]) for key in ("bits", "n", "rep", "target")): row
                    for row in csv.DictReader(incoming, delimiter="\t")}
    rows = list(compare(read_cases(args.fixture), baseline, args.collision_nodes))
    with args.output.open("w", encoding="utf-8", newline="") as outgoing:
        writer = csv.DictWriter(outgoing, rows[0].keys(), delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    print(f"Matched {len(rows)} held-out queries")


if __name__ == "__main__":
    main()
