import TapeCost
import StackStock
import IntegerMultBounds.MathlibTM2.Statement

/-! Adapt the exact public statement of the upstream multiplication result.
This file can be checked with the upstream statement alone. The independent
theorem import is in UpstreamProof.lean. -/

namespace AlteaLeanBridge

open Turing Computability Filter Asymptotics
open DistinctSums DistinctSums.Executable DistinctSums.Executable.BitRAM
open DistinctSums.Executable.BitRAM.Arithmetic

abbrev upstreamCodec : MulCodec :=
  ⟨Bool ⊕ Bool,Bool,IntegerMultBounds.MathlibTM2.pairEnc,encodingNatBool.encode,
    decodeNat,decode_encodeNat⟩

private theorem pos_num_length (n : PosNum) : (encodePosNum n).length=Nat.size (n:ℕ) := by
  induction n with
  | one => rfl
  | bit0 n ih =>
    rw [PosNum.cast_bit0]
    have hn : (n:ℕ)≠0 := (PosNum.cast_pos n).ne'
    have h : Nat.bit false (n:ℕ)≠0 := by simp [hn]
    rw [show (n:ℕ)+(n:ℕ)=Nat.bit false n by rw [Nat.bit_val]; simp; omega]
    change (false::encodePosNum n).length=Nat.size (Nat.bit false (n:ℕ))
    rw [Nat.size_bit h]
    simp only [List.length_cons,ih]
  | bit1 n ih =>
    rw [PosNum.cast_bit1]
    have h : Nat.bit true (n:ℕ)≠0 := by simp
    rw [show (n:ℕ)+(n:ℕ)+1=Nat.bit true n by rw [Nat.bit_val]; simp; omega]
    change (true::encodePosNum n).length=Nat.size (Nat.bit true (n:ℕ))
    rw [Nat.size_bit h]
    simp only [List.length_cons,ih]

private theorem num_length (n : Num) : (encodeNum n).length=Nat.size (n:ℕ) := by
  cases n with
  | zero => rfl
  | pos p => exact pos_num_length p

private theorem nat_binary_length (n : ℕ) : (encodeNat n).length=Nat.size n := by
  simpa only [encodeNat,Num.to_of_nat] using num_length (n:Num)

/-- This is the precise LSBF codec used by the pinned upstream statement. -/
theorem upstreamLengths : CodecLengths upstreamCodec where
  inputBound := by
    intro x y b hx hy
    have hX := Nat.size_le.mpr hx
    have hY := Nat.size_le.mpr hy
    change ((encodeNat x).map Sum.inl ++ (encodeNat y).map Sum.inr :
      List (Bool ⊕ Bool)).length≤2*b
    rw [List.length_append,List.length_map,List.length_map,nat_binary_length,nat_binary_length]
    omega
  outputBound := by
    intro x b hx
    change (encodeNat x).length≤b
    rw [nat_binary_length]
    exact Nat.size_le.mpr hx

/-- Numeric coefficient of the width-sensitive tariff. -/
def tapeCoefficient (r : SimulationTariff) (C : ℕ) : ℕ :=
  6*r.perTransition*C+2*r.perInputBit+2*r.perOutputBit

/-- The positive-width part of the tape tariff is linear times one
binary logarithm. Newton quotient/remainder adds one more logarithm. -/
theorem tape_tariff_positive (r : SimulationTariff) (C b : ℕ) (hb : 0<b) :
    tapeTariff r C b=tapeCoefficient r C*(bits b)^1*b := by
  simp [tapeTariff,hb.ne',tapeCoefficient]

/-- Unpack the upstream existential statement without using a classical
choice in the executable driver. The cost constant stays outside the code. -/
theorem extract_tape_backend (statement : IntegerMultBounds.MathlibTM2.Statement)
    (r : SimulationTariff) :
    ∃ (m : MulMachine upstreamCodec) (C : ℕ),
      (tapeMultiplier r m).Bounded (tapeTariff r C) := by
  obtain ⟨κ,hκ,m,hm⟩ := statement
  obtain ⟨C,hC⟩ := uniform_step_tariff m.time κ hκ.le hm
  exact ⟨m,C,tape_tariff_bound upstreamLengths r m C hC⟩

/-- The handoff theorem exposes the simulation tariff. At this boundary,
multiplication and quotient/remainder both get their allowance from one
quasilinear tape step estimate, with a polynomial in the original input
sizes rather than in the maximum arithmetic operand width. -/
theorem tape_solver_exponent
    (statement : IntegerMultBounds.MathlibTM2.Statement)
    (r : SimulationTariff) (W : ℕ) (hW : 1≤W) :
    ∃ (m : MulMachine upstreamCodec) (C : ℕ),
      ∀ (weights : List ℤ) (target : ℤ)
        (distinct : Distinct (fun i : Fin weights.length => weights[i])),
        let B := 2*(draftAccounts weights target).2
        let M := tapeTariff r C
        let d := widthBudget weights.length (primeMagnitudeBits weights)
        let a := reductionConstant (tapeCoefficient r C) 1*d^2
        (backend (tapeMultiplier r m)).Realizes (tariff W M) B ∧
        (tariff W M).FastThrough B a ∧
        ((runDraftRAM weights target).trace.cost (tariff W M):ℝ)≤
          (8*(W:ℝ))*
            ((6144*draftOverheadPolynomial weights.length (primeMagnitudeBits weights) a*
              ((weights.length:ℝ)+1)^2+12*(weights.length:ℝ)+262185)*
                (2:ℝ)^((432838/1000000:ℝ)*weights.length)) := by
  obtain ⟨m,C,hM⟩ := extract_tape_backend statement r
  refine ⟨m,C,?_⟩
  intro weights target distinct
  let B := 2*(draftAccounts weights target).2
  have h := polynomial_allowance_fast_through weights target W (tapeTariff r C)
    (tapeCoefficient r C) 1 distinct (fun b _ hb => (tape_tariff_positive r C b hb).le)
  exact ⟨backend_realizes (tapeMultiplier r m) (tapeTariff r C) hM (tape_tariff_mono r C) W B,
    h,run_draft_ram_exponential weights target distinct (tariff W (tapeTariff r C)) _ hW h⟩

/-- Charging logarithmic-width stack addresses preserves the same
exponential term. The allowance gains one polynomial factor. -/
theorem indexed_tape_solver_exponent
    (statement : IntegerMultBounds.MathlibTM2.Statement)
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
                (2:ℝ)^((432838/1000000:ℝ)*weights.length)) := by
  obtain ⟨m,C,hM⟩ := extract_tape_backend statement r
  refine ⟨m,C,?_⟩
  intro weights target distinct
  let M := indexedTapeTariff r C
  have hbound (b : ℕ) (hb : 0<b) : M b≤tapeCoefficient r C*(bits b)^2*b := by
    rw [show M b=bits b*tapeTariff r C b by rfl,tape_tariff_positive r C b hb]
    exact le_of_eq (by ring)
  have h := polynomial_allowance_fast_through weights target W M
    (tapeCoefficient r C) 2 distinct (fun b _ hb => hbound b hb)
  refine ⟨?_,h,run_draft_ram_exponential weights target distinct (tariff W M) _ hW h⟩
  exact backend_realizes (indexedTapeMultiplier r m) M (indexed_tape_tariff_bound r m C hM)
    (indexed_tape_tariff_mono r C) W _

end AlteaLeanBridge
