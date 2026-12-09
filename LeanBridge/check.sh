#!/usr/bin/env bash
set -euo pipefail

mode=${1:?usage: bash check.sh boundary|full WORK_DIRECTORY}
work=${2:?specify the separate build directory}
case "$mode" in
  boundary|full) ;;
  *) echo "Expected boundary or full" >&2; exit 2 ;;
esac

src=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
commit=94b7e77e6710fe394b1a603a8f940f2f08928f45
mkdir -p -- "$work"
cd -- "$work"
if [[ ! -e upstream ]]; then
  git clone --no-checkout https://github.com/platypii/integer-mult-bounds-lean.git upstream
  git -C upstream checkout --detach "$commit"
fi
if [[ $(git -C upstream rev-parse HEAD) != "$commit" ]]; then
  echo "The separate upstream checkout must be at $commit" >&2
  exit 2
fi

python3 "$src/prepare_solver.py" "$src/../Lean" solver
cp -- "$src/"*.lean solver/
cd upstream

lib=.lake/build/lib/lean
statement=IntegerMultBounds/MathlibTM2/Statement
theorem=IntegerMultBounds/MathlibTM2/Theorem
mapfile -t mathlib_imports < <(sed -n 's/^import \(Mathlib\..*\)/\1/p' ../solver/*.lean | sort -u)
if [[ "$mode" == full && ! -f "$lib/$theorem.olean" ]]; then
  lake exe cache get "$theorem.lean" "${mathlib_imports[@]}"
  python3 scripts/build-lean-guarded.py --budget-gib "${BRIDGE_BUDGET_GIB:-26}" \
    +IntegerMultBounds.MathlibTM2.Theorem
elif [[ ! -f "$lib/$statement.olean" ]]; then
  lake exe cache get "$statement.lean" "${mathlib_imports[@]}"
  mkdir -p -- "$lib/IntegerMultBounds/MathlibTM2"
  lake env lean -DwarningAsError=true -o "$lib/$statement.olean" "$statement.lean"
fi

for module in DistinctSums Arithmetic; do
  lake env lean -Dlinter.deprecated=false --root=../solver \
    -o "$lib/$module.olean" "../solver/$module.lean"
done
for module in TapeAdapter StackStock WidthBudget TapeCost WordStack UpstreamBoundary \
  IndexedMachine BinaryTransport WordBank WordTransport SymbolCodes WordLine WordMachine WordIO \
  WordMultiplier RetunedKaratsuba Audit; do
  lake env lean -DwarningAsError=true --root=../solver \
    -o "$lib/$module.olean" "../solver/$module.lean"
done
if [[ "$mode" == full ]]; then
  lake env lean -DwarningAsError=true --root=../solver \
    -o "$lib/UpstreamProof.olean" ../solver/UpstreamProof.lean
fi
