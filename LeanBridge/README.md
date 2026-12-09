# Bit-cost RAM bridge

This separate build uses Lean and Mathlib 4.34.1. It pins the upstream multiplication project at `94b7e77e6710fe394b1a603a8f940f2f08928f45` and ports copies of the two solver proof modules. The main solver proof project still uses Lean 4.28.0. [Upstream statement](https://github.com/platypii/integer-mult-bounds-lean/blob/94b7e77e6710fe394b1a603a8f940f2f08928f45/IntegerMultBounds/MathlibTM2/Statement.lean)

## Checks

- `TapeAdapter.lean` runs a supplied machine until halt and proves its output and transition count against Mathlib's semantics. Its termination proof is erased.
- `StackStock.lean` proves that each fixed machine uses a finite inventory of reachable stack symbols and executes a bounded number of stack and control commands per transition.
- `TapeCost.lean` transfers the upstream asymptotic bound to an all-width tariff and bounds the number of bits needed for stack offsets. `WordStack.lean` proves the effects and three-instruction cost of push, pop and peek using the solver's actual word instructions. It also verifies disjoint address regions and a one-load lookup for a preinstalled finite callback.
- `WidthBudget.lean` bounds the logarithm of the solver's arithmetic capacity by a polynomial in the original input parameters.
- `UpstreamBoundary.lean` connects the multiplication tariff to Newton quotient/remainder and proves the solver's $O^*(2^{0.432838n})$ trace bound from the public upstream statement and a supplied simulation tariff. Charging for address width makes the multiplication tariff $O(b\log^2(b+1))$ and the division tariff $O(b\log^3(b+1))$. The solver's exponential term is the same. `Audit.lean` runs two small tape execution checks and prints the axioms of the bridge theorems.
- `IndexedMachine.lean` implements the addressed-cell machine and proves that its complete execution matches Mathlib's machine, with an explicit bound on its dispatched commands.
- `BinaryTransport.lean` implements the upstream LSBF codec at the binary-buffer boundary, including the two operand tags. Lean proves that a complete run returns the canonical product bits. The measured solver theorem gets its tariff from the selected machine and charges address width, each dispatched command, and seven word instructions per copied symbol. It discharges the trace allowance for both multiplication and Newton division and retains the same exponent.
- `WordBank.lean` verifies pointer-slot operations, live cells, and both stack-read paths. `WordTransport.lean` verifies complete disjoint buffer transfers including register setup. `SymbolCodes.lean` compiles the finite reachable alphabet and proves that it preserves the source machine's transitions.
- `WordLine.lean` compiles a source line to counted RAM word blocks. `WordMachine.lean` composes those blocks over a full run, proves the shared memory invariant, and supplies logarithmic-width words for stack addresses and finite codes.
- `WordIO.lean` initializes pointers, loads tagged symbols, runs the word blocks, and reads the binary output in order. Its physical RAM interface loads and translates each source word in eleven instructions and charges three additional instructions per bit to store the decoded output. `WordMultiplier.lean` verifies both interfaces against the upstream codec and derives a width-sensitive multiplier tariff for the binary-buffer interface from the executed word blocks. Its solver theorem discharges both multiplication and Newton division at the same exponent.
- `UpstreamProof.lean` specializes the word-block theorem to the pinned upstream proof. On December 6, 2026, the full local Lean 4.34.1 build and final import passed. The axiom audit for `upstream_word_solver_exponent` reports only `propext`, `Classical.choice`, and `Quot.sound`. The targeted `lake env leanchecker UpstreamProof` replay also passed with its imports loaded.
- `RetunedKaratsuba.lean` checks the stage exponents and finite rounding for a smaller prefix. It also proves the stage width charge used in the pen-and-paper argument. The executable draft retains its original split.

The word-block result uses the solver's existing mixed-level RAM. The arithmetic boundary supplies canonical LSBF buffers. Their natural-number encoding and decoding specify the values at that boundary. The compiled machine uses finite precomputed continuations and emits one trace of actual `runWords` blocks, including the stack and control work, pointer initialization, tagged pushes, and output reads. The theorem supplies the arithmetic tariff internally for this model.

The binary-buffer representation, fixed-machine preprocessing, and block composition are explicit model choices. The theorem gives an existential backend from the upstream existential machine. The physical buffer theorem starts with source words and tag tables in reserved RAM locations and places the product bits at the specified output addresses. Native extraction and flattening the word blocks into one fixed `Array Instruction` program are outside the checked model.

## Reproduce

Run these commands from Bash with Git, Python 3 and Elan available. On Windows, run them in WSL and put the build directory on its Linux filesystem.

```bash
bash check.sh boundary ~/altea-lean-bridge
bash check.sh full ~/altea-lean-bridge
```

`boundary` checks the solver port and bridge against the public statement. `full` also builds and imports `IntegerMultBounds.MathlibTM2.Theorem`. The upstream proof cone has thousands of modules, so reuse the build directory across runs. Set `BRIDGE_BUDGET_GIB` and `LEAN_NUM_THREADS` to fit the machine.
