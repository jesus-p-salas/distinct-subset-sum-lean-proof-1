import WordMultiplier
import IntegerMultBounds.MathlibTM2.Theorem

namespace AlteaLeanBridge

open DistinctSums DistinctSums.Executable DistinctSums.Executable.BitRAM
open DistinctSums.Executable.BitRAM.Arithmetic

/-- Specialize the bridge to the pinned upstream proof. -/
theorem upstream_indexed_solver_exponent
    (r : SimulationTariff) (W : ℕ) (hW : 1≤W) :
    ∃ (m : MulMachine upstreamCodec) (C : ℕ),
      ∀ (weights : List ℤ) (target : ℤ)
        (distinct : Distinct (fun i : Fin weights.length => weights[i])),
        let B := 2*(draftAccounts weights target).2
        let M := indexedTapeTariff r C
        let d := widthBudget weights.length (primeMagnitudeBits weights)
        let a := reductionConstant (tapeCoefficient r C) 2*d^3
        (backend (indexedTapeMultiplier r m)).Realizes (tariff W M) B ∧
        (tariff W M).FastThrough B a ∧
        ((runDraftRAM weights target).trace.cost (tariff W M):ℝ)≤
          (8*(W:ℝ))*
            ((6144*draftOverheadPolynomial weights.length (primeMagnitudeBits weights) a*
              ((weights.length:ℝ)+1)^2+12*(weights.length:ℝ)+262185)*
                (2:ℝ)^((432838/1000000:ℝ)*weights.length)) :=
  indexed_tape_solver_exponent IntegerMultBounds.MathlibTM2.statement r W hW

#print axioms upstream_indexed_solver_exponent

/-- Use the exact upstream supply theorem and the measured binary
executor. Its tariff is derived from the selected machine. -/
theorem upstream_measured_solver_exponent (W : ℕ) (hW : 1≤W) :
    ∃ (m : MulMachine upstreamCodec) (C : ℕ)
      (hC : ∀ n, m.time n≤C*((n+1)*bits n)),
      ∀ (weights : List ℤ) (target : ℤ)
        (distinct : Distinct (fun i : Fin weights.length => weights[i])),
        let B := 2*(draftAccounts weights target).2
        let M := indexedTapeTariff (measuredTariff m) C
        let d := widthBudget weights.length (primeMagnitudeBits weights)
        let a := reductionConstant (tapeCoefficient (measuredTariff m) C) 2*d^3
        (backend (binaryMultiplier m C hC)).Realizes (tariff W M) B ∧
        (tariff W M).FastThrough B a ∧
        ((runDraftRAM weights target).trace.cost (tariff W M):ℝ)≤
          (8*(W:ℝ))*
            ((6144*draftOverheadPolynomial weights.length (primeMagnitudeBits weights) a*
              ((weights.length:ℝ)+1)^2+12*(weights.length:ℝ)+262185)*
                (2:ℝ)^((432838/1000000:ℝ)*weights.length)) :=
  measured_binary_solver_exponent IntegerMultBounds.MathlibTM2.statement W hW

#print axioms upstream_measured_solver_exponent

/-- Instantiate the verified word-block compiler using the full upstream proof. -/
theorem upstream_word_solver_exponent (W : ℕ) (hW : 1≤W) :
    ∃ (multiplier : Multiplier) (A : ℕ),
      multiplier.Bounded (wordMulTariff A) ∧
      ∀ (weights : List ℤ) (target : ℤ)
        (distinct : Distinct (fun i : Fin weights.length => weights[i])),
        let B := 2*(draftAccounts weights target).2
        let M := wordMulTariff A
        let d := widthBudget weights.length (primeMagnitudeBits weights)
        let a := reductionConstant A 2*d^3
        (backend multiplier).Realizes (tariff W M) B ∧
        (tariff W M).FastThrough B a ∧
        ((runDraftRAM weights target).trace.cost (tariff W M):ℝ)≤
          (8*(W:ℝ))*
            ((6144*draftOverheadPolynomial weights.length (primeMagnitudeBits weights) a*
              ((weights.length:ℝ)+1)^2+12*(weights.length:ℝ)+262185)*
                (2:ℝ)^((432838/1000000:ℝ)*weights.length)) :=
  word_solver_exponent IntegerMultBounds.MathlibTM2.statement W hW

#print axioms upstream_word_solver_exponent

end AlteaLeanBridge
