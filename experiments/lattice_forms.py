"""Sparse integer forms that become fixed at a layer of lattice search."""

import argparse
import csv
from collections import defaultdict
from dataclasses import dataclass
from math import gcd
from pathlib import Path
from random import Random

from entropy_blocks import subset_sums
from lattice_budget import PreparedLattice, RankBudget, read_cases
from lattice_cube import CubeGate
from lattice_embedding import kernel_scale


@dataclass
class Form:
    coefficients: dict
    dots: list


@dataclass
class FixedForm:
    step: int
    tail: list
    residue_table: dict
    capacity: int


class SparseForms:
    def __init__(self, lattice, support_limit, digits=(0, 1)):
        n = lattice.n
        rows = lattice.basis.rows
        self.digits = digits
        self.setup = n * n
        self.levels = [[] for _ in range(n)]
        active = [Form({j: 1}, [row[j] for row in rows]) for j in range(n)]

        for i in range(n):
            touching = []
            dormant = []
            self.setup += len(active)
            for form in active:
                (touching if form.dots[i] else dormant).append(form)
            if not touching:
                continue
            pivot = min(touching, key=lambda form: (len(form.coefficients), abs(form.dots[i])))
            self.setup += len(touching)
            self.choose_filter(i, touching, digits)

            pivot_step = pivot.dots[i]
            for form in touching:
                if form is pivot:
                    continue
                scale = form.dots[i]
                merged = {j: value * pivot_step for j, value in form.coefficients.items()}
                for j, value in pivot.coefficients.items():
                    merged[j] = merged.get(j, 0) - value * scale
                self.setup += len(form.coefficients) + len(pivot.coefficients) + len(merged)
                coefficients = {j: value for j, value in merged.items() if value}
                if len(coefficients) > support_limit:
                    continue
                divisor = gcd(*coefficients.values())
                self.setup += 2 * len(coefficients)
                coefficients = {j: value // divisor for j, value in coefficients.items()}
                dots = [0] * (i + 1)
                for left, right in zip(form.dots[i + 1:], pivot.dots[i + 1:]):
                    dots.append((left * pivot_step - right * scale) // divisor)
                self.setup += n
                dormant.append(Form(coefficients, dots))
            active = dormant

    def choose_filter(self, i, touching, digits):
        best = None
        for form in touching:
            if len(form.coefficients) < 2:
                continue
            values = {0}
            for coefficient in form.coefficients.values():
                self.setup += len(values) * len(digits)
                values = {value + coefficient * digit for value in values for digit in digits}
            residue_table = defaultdict(list)
            step = form.dots[i]
            for value in values:
                residue_table[value % abs(step)].append(value)
            tail = [(j, value) for j, value in enumerate(form.dots[i + 1:], i + 1) if value]
            self.setup += len(form.dots) - i - 1 + len(values)
            capacity = max(map(len, residue_table.values()))
            rank = (capacity, len(tail), len(form.coefficients))
            if best is None or rank < best[0]:
                best = (rank, FixedForm(step, tail, dict(residue_table), capacity))
        if best is not None:
            self.levels[i].append(best[1])


def audit():
    rng = Random(23508)
    queries = audits = 0
    for n in range(2, 8):
        for rep in range(10):
            weights = [rng.randrange(4 if rep % 3 == 0 else 30) for _ in range(n)]
            if rep % 3 == 1:
                weights[0] += 1 << 50
            brute = subset_sums(weights[::-1])
            witness = {}
            for mask, target in enumerate(brute):
                rank = (mask.bit_count(), mask)
                if target not in witness or rank < witness[target]:
                    witness[target] = rank
            lattice = PreparedLattice(weights, adjacent_first=True)
            targets = set(range(-1, min(sum(weights) + 2, 55))) | set(witness)
            targets.update(sum(weights) - target for target in tuple(targets))
            for width in (2, 4):
                forms = SparseForms(lattice, width)
                gate = CubeGate(lattice, False, True, linear=forms)
                bound = RankBudget(lattice.norms, 4, gate.rank_caps())
                for target in targets:
                    mask, work = gate.solve(target, canonical=True)
                    assert mask == witness.get(target, (0, None))[1]
                    assert work.nodes <= bound.bound(lattice.radius_numerator(target), lattice.span_denominator)
                    queries += 1
            ternary = SparseForms(lattice, 3, (-1, 0, 1))
            relation, complete, _ = CubeGate(lattice, True, True, linear=ternary).check_collisions(100_000)
            assert complete and (relation is None) == (len(brute) == len(witness))
            if relation is not None:
                assert any(relation) and sum(value * w for value, w in zip(relation, weights)) == 0
            audits += 1
    print(f"Matched {queries} brute-force canonical form queries and {audits} collision controls", flush=True)


def measure(cases, controls):
    for case in cases:
        weights = case["weights"]
        n, bits, rep = len(weights), case["bits"], case["rep"]
        lattice = PreparedLattice(weights, adjacent_first=True)
        for width in (2, 3, 4):
            forms = SparseForms(lattice, width)
            gate = CubeGate(lattice, False, True, linear=forms)
            bound = RankBudget(lattice.norms, 4, gate.rank_caps())
            for index, query in enumerate(case["queries"]):
                target, expected = query["target"], query["mask"]
                control = controls[(bits, n, rep, target)]
                assert (int(control["mask"]) if control["mask"] else None) == expected
                mask, work = gate.solve(target)
                assert mask == expected, (bits, n, rep, target, width)
                estimate = bound.bound(lattice.radius_numerator(target), lattice.span_denominator)
                assert work.nodes <= estimate <= int(control["target_bound"])
                yield dict(bits=bits, n=n, rep=rep, support=width, target=target, yes=int(mask is not None),
                           mask=mask, batch_setup=(lattice.setup_work + gate.setup if index == 0 else 0),
                           form_setup=forms.setup, search=work.total, nodes=work.nodes, form_tests=work.form_tests,
                           form_terms=work.form_terms, form_candidates=work.form_candidates,
                           form_rejections=work.form_rejections, available_forms=sum(map(len, forms.levels)),
                           all_target_bound=bound.prefix_counts[-1], target_bound=estimate,
                           rank_setup=bound.work if index == 0 else 0,
                           reference=control["search"], reference_setup=control["batch_setup"],
                           factored_cold_setup=control["factored_cold_setup"], factored_batch_setup=control["factored_batch_setup"],
                           factored_search=control["factored_search"])
        print(f"Matched {bits}-bit n={n} rep={rep}", flush=True)


def classify(cases, node_limit):
    for case in cases:
        weights = case["weights"]
        n, bits, rep = len(weights), case["bits"], case["rep"]
        if n < 32:
            continue  # The prior sphere audit finished on every smaller input.
        scales = (1, kernel_scale(weights)) if n >= 36 else (1,)
        for factor in scales:
            lattice = PreparedLattice([w * factor for w in weights], adjacent_first=True, lovasz=(7, 8))
            forms = SparseForms(lattice, 4, (-1, 0, 1)) if factor == 1 else None
            gate = CubeGate(lattice, True, True, linear=forms)
            relation, complete, work = gate.check_collisions(node_limit)
            if relation is not None:
                assert any(relation) and sum(value * w for value, w in zip(relation, weights)) == 0
            status = "collision" if relation is not None else "collision-free" if complete else "unresolved"
            embedding = "plain-forms" if factor == 1 else "kernel"
            print(f"{bits}-bit n={n} rep={rep} {embedding}: {status}, {work.nodes} classification nodes", flush=True)
            yield dict(bits=bits, n=n, rep=rep, embedding=embedding, scale=factor, status=status,
                       nodes=work.nodes, search=work.total, lattice_setup=lattice.setup_work + (n if factor != 1 else 0),
                       gate_setup=gate.setup, relation=relation)
            if status != "unresolved":
                break


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixture", type=Path)
    parser.add_argument("reference", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--classify", action="store_true")
    parser.add_argument("--collision-nodes", type=int, default=1_000_000)
    args = parser.parse_args()
    if args.classify:
        rows = list(classify(read_cases(args.fixture), args.collision_nodes))
    else:
        audit()
        with args.reference.open(encoding="utf-8-sig", newline="") as incoming:
            controls = {tuple(int(row[key]) for key in ("bits", "n", "rep", "target")): row
                        for row in csv.DictReader(incoming, delimiter="\t") if row["method"] == "revealed-bits"}
        rows = list(measure(read_cases(args.fixture), controls))
    with args.output.open("w", encoding="utf-8", newline="") as outgoing:
        writer = csv.DictWriter(outgoing, rows[0].keys(), delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


if __name__ == "__main__":
    main()
