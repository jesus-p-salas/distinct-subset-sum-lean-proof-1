"""Prepare a separate Lean 4.34 copy of the two 4.28 solver files."""
from pathlib import Path
import sys

source, destination = map(Path, sys.argv[1:])
destination.mkdir(parents=True, exist_ok=True)
text = (source / "DistinctSums.lean").read_text(encoding="utf-8")

def replace(old, new):
    global text
    if text.count(old) != 1:
        raise ValueError(f"Port context changed: {old[:100]}")
    text = text.replace(old, new)

replace("    simpa [Nat.clog_pow _ _ (by decide : 1 < 2), a] using Nat.clog_mono_right 2 hx",
        "    have hh := Nat.clog_mono_right 2 hx\n    rw [show Nat.clog 2 (2^12)=12 by decide] at hh\n    exact hh")
replace("    simpa [a,Nat.clog_pow _ _ (by decide : 1<(2:ℕ))] using Nat.clog_mono_right 2 hx",
        "    have hh := Nat.clog_mono_right 2 hx\n    rw [show Nat.clog 2 (2^12)=12 by decide] at hh\n    exact hh")
replace("  intro target htarget\n  dsimp only\n  by_cases hRank",
        "  intro target htarget\n  by_cases hRank")
replace("  convert h using 2\n  unfold overhead c\n  ring",
        "  convert h using 2 <;> first | rfl | (unfold overhead c; ring)")
replace("  refine ⟨hx,hy,?_⟩\n  dsimp only\n  let bits",
        "  refine ⟨hx,hy,?_⟩\n  let bits")
replace("  convert h using 2\n  unfold runPackedBuckets dense hist\n  ring",
        "  convert h using 2 <;> first | rfl | (unfold runPackedBuckets dense hist; ring)")
replace("  simpa only [runPackedBuckets, rotatedBucketJoins, List.map_map, Function.comp_def] using\n    signed_join_mem_exact",
        "  simpa only [runPackedBuckets, rotatedBucketJoins, List.map_map, Function.comp_def,ExactSplit.bucket] using\n    signed_join_mem_exact")
replace("  · simpa [naturalBits,hx] using hw", "  · simpa [naturalBits,hx] using Nat.succ_le_of_lt hw")
replace("by simpa [ProductTree.bits,ProductTree.leaves,leafVolume] using h",
        "by simpa [ProductTree.bits,ProductTree.leaves,leafVolume,ProductTree.valid] using h")
replace("(2^(a-k)) (by intro i _; dsimp only; split <;> simp)",
        "(2^(a-k)) (by intro i _; split <;> simp)")
replace("  apply Nat.mul_le_mul_right\n  dsimp only\n  change _≤(2*d+4)*(d+2)",
        "  apply Nat.mul_le_mul_right\n  change _≤(2*d+4)*(d+2)")
replace("    dsimp only at hh\n    rw [mask_concat_div",
        "    rw [mask_concat_div")
replace("    simpa [remainderRun,remainderPass,Trace.regular,Trace.capacity] using ha",
        "    simpa [remainderRun,remainderPass,Trace.regular,Trace.capacity] using Nat.succ_le_of_lt ha")
(destination / "DistinctSums.lean").write_text(text, encoding="utf-8")
arithmetic = (source / "Arithmetic.lean").read_text(encoding="utf-8")
for old, new in [
    ("simpa [bits,hz] using hb", "simpa [bits,hz] using Nat.succ_le_of_lt hb"),
    ("  gcongr\n  decide\n\n/-- The model has a zero-width", "  gcongr\n\n/-- The model has a zero-width"),
]:
    if arithmetic.count(old) != 1:
        raise ValueError(f"Arithmetic port context changed: {old[:100]}")
    arithmetic = arithmetic.replace(old, new)
(destination / "Arithmetic.lean").write_text(arithmetic, encoding="utf-8")
