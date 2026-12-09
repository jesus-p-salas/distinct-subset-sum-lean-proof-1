# Distinct subset sums in Lean

Companion code for Jesus Salas's preliminary research note, **A Deterministic $O^*(2^{0.432838n})$ Algorithm for Subset Sum with Distinct Subset Sums**. [Read the paper on arXiv (2612.13445v1)](https://arxiv.org/abs/2612.13445v1).

Given integer weights whose $2^n$ subset sums are distinct, the algorithm returns the unique subset of sum $t$ or reports that no such subset exists. The worst-case bound includes preprocessing for one target and holds for both outcomes. The algorithm represents each possible witness in several ways, constructs a prime and a residue cover that keep at least one representation, and checks the remaining candidates by exact integer lookup.

## Check the solver

Use Bash on Linux or WSL with Git, Python 3, and [Elan](https://github.com/leanprover/elan). Start at the repository root. The solver uses Lean and Mathlib 4.28.0. The manifest records the dependency revisions.

~~~bash
cd Lean
lake exe cache get
lake build
~~~

| File | What to inspect |
| --- | --- |
| [DistinctSums.lean](Lean/DistinctSums.lean) | The raw-input solver, its YES and NO specification in `solve_draft_spec`, and the stage bounds combined in `solve_draft_counted_exponential`. |
| [Arithmetic.lean](Lean/Arithmetic.lean) | Verified Karatsuba multiplication and Newton quotient with remainder. The original split needs a quasi-linear multiplication tariff for the headline exponent. |
| [UpstreamProof.lean](LeanBridge/UpstreamProof.lean) | `AlteaLeanBridge.upstream_word_solver_exponent` instantiates the arithmetic backend and proves the cost bound for the recorded solver execution. |

## Check the runtime theorem

From the repository root, run the following command with a separate writable build directory. The script prepares copies of the solver for Lean and Mathlib 4.34.1, fetches the pinned multiplication proof, and checks the bridge through its final theorem. The upstream dependency contains thousands of modules. The build directory can be reused.

~~~bash
bash LeanBridge/check.sh full ~/altea-lean-bridge
~~~

To check the interface against the upstream statement alone, select the `boundary` mode. After a full build, the following command replays the final module with its imports loaded.

~~~bash
cd ~/altea-lean-bridge/upstream
lake env leanchecker UpstreamProof
~~~

The checked cost is $O(W\,\mathrm{poly}(L)\,2^{0.432838n})$, where $L$ is the encoded input length and $W$ is the tariff for an ordinary word operation. A tariff polynomial in $L$ gives the paper's exponent. The Lean trace uses counters and explicit charges for ordinary solver work and verifies the multiplication word blocks with binary input and output. The paper explains how the counters account for the functional algorithm's ordinary operations. The [bridge README](LeanBridge/README.md) gives the model boundary, toolchain details, and axiom audit.

## Reproduce the pilot

The note compares two batches with 32 items of 57 bits each. The fixture also includes other sizes. From the repository root, the commands below reproduce the prime audit and the two saved work ledgers. The Python pilot uses the standard library. The factored meet-in-the-middle control uses the .NET 9 SDK.

~~~bash
cd experiments
python3 representation_prime_score.py Evidence/lattice-scale-inputs.jsonl /tmp/prime-score.tsv
diff --strip-trailing-cr Evidence/representation-prime-score.tsv /tmp/prime-score.tsv
dotnet build baseline/Baseline.csproj
dotnet run --project baseline --no-build -- Evidence/lattice-scale-inputs.jsonl > /tmp/mitm.tsv
diff --strip-trailing-cr Evidence/lattice-scale-baseline.tsv /tmp/mitm.tsv
~~~

The prime audit compares 588 valuations and sphere collision bounds with independent calculations. The C# control checks the expected mask or NO for each of 56 queries. For the two published rows, select 57-bit inputs with $n=32$. Sum the prime-work proxy, cover-and-list setup, and batch search for the prototype. For the control, charge setup once per batch and add the four search counts. The [collision audit ledger](experiments/Evidence/lattice-scale.tsv) records the distinct-sums check for each input.

## License and attribution

The code uses the [Apache License 2.0](LICENSE). The bridge fetches Kenny Daniel's [MIT-licensed multiplication proof](https://github.com/platypii/integer-mult-bounds-lean/tree/94b7e77e6710fe394b1a603a8f940f2f08928f45) at the revision used by the note. The paper credits OpenAI Codex for assistance with exploration, implementation, Lean formalization, and writing, and Anthropic's Claude Code for technical advice.
