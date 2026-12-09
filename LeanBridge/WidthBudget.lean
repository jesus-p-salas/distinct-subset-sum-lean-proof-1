import Arithmetic
import Batteries.Tactic.OpenPrivate

/-! Close the logarithm of the arithmetic capacity by a polynomial in
the original input size. -/

namespace AlteaLeanBridge

open DistinctSums DistinctSums.Executable DistinctSums.Executable.BitRAM
open DistinctSums.Executable.BitRAM.Arithmetic

/-- Upper bound on the bit length of the largest arithmetic capacity. -/
def widthBudget (n magnitude : ℕ) : ℕ := n+7*draftDimensionBudget n magnitude+26

open private draftHistogramPolynomial draftDirectionPolynomial draftWindowPolynomial in draftOverheadPolynomial

private theorem unit_overhead_expanded (n magnitude : ℕ) :
    let d : ℝ := draftDimensionBudget n magnitude
    draftOverheadPolynomial n magnitude 1=
      58+341*d+652*d^2+576*d^3+248*d^4+40*d^5 := by
  unfold draftOverheadPolynomial draftHistogramPolynomial draftDirectionPolynomial draftWindowPolynomial
  dsimp only
  ring

private theorem unit_overhead_le (n magnitude : ℕ) :
    let d : ℝ := draftDimensionBudget n magnitude
    draftOverheadPolynomial n magnitude 1≤2048*d^5 := by
  let d : ℝ := draftDimensionBudget n magnitude
  have hdN : 1≤draftDimensionBudget n magnitude := by
    unfold draftDimensionBudget
    dsimp only
    omega
  have hd : (1:ℝ)≤d := by change (1:ℝ)≤(draftDimensionBudget n magnitude:ℝ); exact_mod_cast hdN
  have hp (i : ℕ) (hi : i≤5) : d^i≤d^5 := pow_le_pow_right₀ hd hi
  have h₀ : 1≤d^5 := by simpa using hp 0 (by decide)
  have h₁ : d≤d^5 := by simpa using hp 1 (by decide)
  have h₂ := hp 2 (by decide)
  have h₃ := hp 3 (by decide)
  have h₄ := hp 4 (by decide)
  have h₅ : 0≤d^5 := le_trans (by norm_num) h₀
  rw [unit_overhead_expanded]
  change 58+341*d+652*d^2+576*d^3+248*d^4+40*d^5≤2048*d^5
  linarith only [h₀,h₁,h₂,h₃,h₄,h₅]

private theorem unit_coefficient_le (n magnitude : ℕ) :
    let d : ℝ := draftDimensionBudget n magnitude
    6144*draftOverheadPolynomial n magnitude 1*((n:ℝ)+1)^2+12*(n:ℝ)+262185≤
      (2:ℝ)^24*d^7 := by
  let d : ℝ := draftDimensionBudget n magnitude
  have hdN : n+1≤draftDimensionBudget n magnitude := by
    unfold draftDimensionBudget
    dsimp only
    omega
  have hd : (n:ℝ)+1≤d := by
    change (n:ℝ)+1≤(draftDimensionBudget n magnitude:ℝ)
    exact_mod_cast hdN
  have hn : 0≤(n:ℝ) := by positivity
  have hd₁ : 1≤d := by linarith only [hd,hn]
  have hp (i : ℕ) (hi : i≤7) : d^i≤d^7 := pow_le_pow_right₀ hd₁ hi
  have hp₀ : 1≤d^7 := by simpa using hp 0 (by decide)
  have hp₁ : d≤d^7 := by simpa using hp 1 (by decide)
  have hsquare : ((n:ℝ)+1)^2≤d^2 := pow_le_pow_left₀ (by positivity) hd 2
  have ho : draftOverheadPolynomial n magnitude 1≤2048*d^5 := unit_overhead_le n magnitude
  have hd₀ : (0:ℝ)≤d := le_trans (by norm_num) hd₁
  have hb : (2048:ℝ)*d^5≥0 := mul_nonneg (by norm_num) (pow_nonneg hd₀ _)
  have prod := mul_le_mul ho hsquare (by positivity) hb
  have hmain :
      6144*draftOverheadPolynomial n magnitude 1*((n:ℝ)+1)^2≤(6144*2048:ℝ)*d^7 := by
    calc
      _ = 6144*(draftOverheadPolynomial n magnitude 1*((n:ℝ)+1)^2) := by ring
      _ ≤ 6144*((2048*d^5)*d^2) := mul_le_mul_of_nonneg_left prod (by norm_num)
      _ = _ := by ring
  change _≤(2:ℝ)^24*d^7
  norm_num at hmain ⊢
  linarith only [hmain,hp₀,hp₁,hd]

/-- The allowance derived from a polylogarithmic arithmetic tariff is
polynomial in the input parameters, including on the small-input branch. -/
theorem capacity_bits_bound (weights : List ℤ) (target : ℤ)
    (distinct : Distinct (fun i : Fin weights.length => weights[i])) :
    bits (2*(draftAccounts weights target).2)≤
      widthBudget weights.length (primeMagnitudeBits weights) := by
  let n := weights.length
  let magnitude := primeMagnitudeBits weights
  let d := draftDimensionBudget n magnitude
  let B := 2*(draftAccounts weights target).2
  have hC := draft_capacity_exponential weights target distinct
  have hB : (B:ℝ)=(2:ℝ)*(draftAccounts weights target).2 := by dsimp only [B]; push_cast; rfl
  rw [← hB] at hC
  have hExp : (2:ℝ)^((432838/1000000:ℝ)*n)≤(2:ℝ)^n := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h₀ : 0≤(n:ℝ) := by positivity
    linarith
  have hcoef := unit_coefficient_le n magnitude
  have hN : B≤2^25*d^7*2^n := by
    have h : (B:ℝ)≤(2:ℝ)^25*(d:ℝ)^7*(2:ℝ)^n := by
      refine hC.trans ?_
      have hprod := mul_le_mul hcoef hExp (by positivity)
        (by positivity : 0≤(2:ℝ)^24*(d:ℝ)^7)
      calc
        _ ≤ 2*(((2:ℝ)^24*(d:ℝ)^7)*(2:ℝ)^n) := mul_le_mul_of_nonneg_left hprod (by norm_num)
        _ = _ := by ring
    exact_mod_cast h
  have hb : B≤2^(n+7*d+25) := by
    calc
      _ ≤ (2:ℕ)^25*d^7*2^n := hN
      _ ≤ (2:ℕ)^25*(2^d)^7*2^n :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
      _ = _ := by rw [← pow_mul,← pow_add,← pow_add]; congr 1; omega
  change bits B≤n+7*d+26
  have hlt : B<2^(n+7*d+26) := hb.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  by_cases hzero : B=0
  · simp [bits,hzero]
  · exact Nat.succ_le_of_lt ((Nat.log2_lt hzero).mpr hlt)

/-- Instantiate the solver with a genuinely polynomial allowance,
once the multiplier tariff is polylogarithmic per operand bit. -/
theorem polynomial_allowance_fast_through
    (weights : List ℤ) (target : ℤ) (W : ℕ) (M : ℕ → ℕ) (C degree : ℕ)
    (distinct : Distinct (fun i : Fin weights.length => weights[i]))
    (hm : ∀ v≤divisionWorkspace (2*(draftAccounts weights target).2), 0<v →
      M v≤C*(bits v)^degree*v) :
    let B := 2*(draftAccounts weights target).2
    let a := reductionConstant C degree*(widthBudget weights.length (primeMagnitudeBits weights))^(degree+1)
    (tariff W M).FastThrough B a := by
  let B := 2*(draftAccounts weights target).2
  have h := tariff_polylog_fast_through M W B C degree hm
  have hg := capacity_bits_bound weights target distinct
  have ha := Nat.mul_le_mul_left (reductionConstant C degree) (Nat.pow_le_pow_left hg (degree+1))
  dsimp only
  intro b hb
  obtain ⟨hmul,hdiv⟩ := h b hb
  exact ⟨hmul.trans (Nat.mul_le_mul_right b ha),hdiv.trans (Nat.mul_le_mul_right b ha)⟩

end AlteaLeanBridge
