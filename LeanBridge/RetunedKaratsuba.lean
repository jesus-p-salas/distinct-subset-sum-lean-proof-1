import DistinctSums

/-! Numerical check for the stage-by-stage estimate after retuning the
prefix. The executable draft still uses its original prefix fraction. -/

namespace AlteaLeanBridge

open DistinctSums

private theorem karatsuba_power_bound : log2 3 < (8:ℝ)/5 := by
  have h := Real.log_lt_log (by positivity : (0:ℝ)<3^5)
    (by norm_num : (3:ℝ)^5<2^8)
  rw [Real.log_pow,Real.log_pow] at h
  norm_num at h
  unfold log2
  rw [div_lt_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))]
  linarith

/-- The cover, prime, list generation and final join exponents at
`m/n = 0.1684` all fit 0.452 using the conservative 1.6 arithmetic
power. This checks the numbers in the stage formulas. -/
theorem retuned_karatsuba_numbers :
    let a : ℝ := 1684/10000
    let power : ℝ := 8/5
    let H := entropy
    let s := radiusFraction
    log2 3 < power ∧
    a*(1+power*H) < 452/1000 ∧
    a*power*max (log2 3) (2*H) < 452/1000 ∧
    1/4+a*(H+s)/4 < 452/1000 ∧
    1/4+a*(1/2+3*s/4-H/4) < 452/1000 ∧
    1/2-a*(H-s)/2 < 452/1000 := by
  obtain ⟨lo,hi⟩ := entropy_bounds
  have hp := karatsuba_power_bound
  have hmax : max (log2 3) (2*entropy)=2*entropy := max_eq_right (by linarith)
  simp only [hmax,radiusFraction]
  exact ⟨hp,by linarith,by linarith,by linarith,by linarith,by linarith⟩

/-- The charge for a stage with a bound on each call width is the total
width of its calls times that bound raised to the excess arithmetic
power. Using the stage's total width as the bound also covers the trees. -/
theorem stage_width_charge (calls : List ℝ) (B p : ℝ) (hp : 1≤p)
    (h : ∀ b∈calls, 0≤b ∧ b≤B) :
    (calls.map (fun b => b^p)).sum≤calls.sum*B^(p-1) := by
  induction calls with
  | nil => simp
  | cons b tail ih =>
    obtain ⟨hb,hmax⟩ := h b List.mem_cons_self
    have step : b^p≤b*B^(p-1) := by
      by_cases hz : b=0
      · subst b
        rw [Real.zero_rpow (by linarith : p≠0),zero_mul]
      · have hpos : 0<b := lt_of_le_of_ne hb (Ne.symm hz)
        calc
          b^p = b^(1+(p-1)) := by congr 1; ring
          _ = b*b^(p-1) := by rw [Real.rpow_add hpos,Real.rpow_one]
          _ ≤ b*B^(p-1) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hb hmax (by linarith)) hb
    simp only [List.map_cons,List.sum_cons,add_mul]
    exact add_le_add step (ih (fun v hv => h v (List.mem_cons_of_mem _ hv)))

/-- Logarithms of the arithmetic-weighted stage volumes. The two prime
terms can each use the whole-stage width bound for its own volume. -/
noncomputable def karatsubaStageLogs (n m j ell h : ℝ) : Fin 6 → ℝ :=
  ![(8/5)*m*log2 3, (16/5)*h, m+(8/5)*h, (m+ell)/2+1,
    m/2+j+(n-m-ell)/2+1, (n+j-h)/2+2]

/-- Keep the binomial entropy error and all integer-rounding slack in
the checked comparison. The remaining cost multipliers are polynomial. -/
theorem rounded_retuned_karatsuba_budget (n m j ell h E : ℝ)
    (hn : 0≤n) (hE : 0≤E)
    (hm : (1684/10000:ℝ)*n-1≤m ∧ m≤(1684/10000:ℝ)*n)
    (hj : radiusFraction*m-1≤j ∧ j≤radiusFraction*m)
    (hh : entropy*m-E≤h ∧ h≤entropy*m+E)
    (he : (n-2*m+h+j)/2-1≤ell ∧ ell≤(n-2*m+h+j)/2) :
    ∀ i, karatsubaStageLogs n m j ell h i≤(452/1000:ℝ)*n+4*E+4 := by
  obtain ⟨_,hcov,hprime,hl,hr,hjoin⟩ := retuned_karatsuba_numbers
  obtain ⟨eLo,eHi⟩ := entropy_bounds
  have hlog : 0≤log2 3 := by unfold log2; positivity
  have hlhs := mul_le_mul_of_nonneg_left hm.2 (by positivity : 0≤(8/5:ℝ)*log2 3)
  have hpower := mul_le_mul_of_nonneg_left (le_max_left (log2 3) (2*entropy))
    (by norm_num : 0≤(1684/10000:ℝ)*(8/5))
  have hpower' := mul_le_mul_of_nonneg_left (le_max_right (log2 3) (2*entropy))
    (by norm_num : 0≤(1684/10000:ℝ)*(8/5))
  have h₀ : (1684/10000:ℝ)*(8/5)*log2 3≤452/1000 := hpower.trans hprime.le
  have h₁ : (1684/10000:ℝ)*(8/5)*(2*entropy)≤452/1000 := hpower'.trans hprime.le
  have he0 : 0≤entropy := by linarith
  have hs0 : 0≤radiusFraction := by norm_num [radiusFraction]
  have h₄ : 0≤1/2+3*radiusFraction/4-entropy/4 := by norm_num [radiusFraction]; linarith
  have h₅ : 0≤(entropy-radiusFraction)/2 := by norm_num [radiusFraction]; linarith
  have h₅' : (entropy-radiusFraction)/2≤1 := by norm_num [radiusFraction]; linarith
  have x1 := mul_le_mul_of_nonneg_left hm.2 he0
  have x2 := mul_le_mul_of_nonneg_left hm.2 hs0
  have x4 := mul_le_mul_of_nonneg_left hm.2 h₄
  have x5 := mul_le_mul_of_nonneg_left hm.1 h₅
  intro i
  fin_cases i
  · change (8/5:ℝ)*m*log2 3≤_
    have b := mul_le_mul_of_nonneg_right h₀ hn
    nlinarith only [b,hlhs,hE]
  · change (16/5:ℝ)*h≤_
    have b := mul_le_mul_of_nonneg_right h₁ hn
    linarith [hh.2]
  · change m+(8/5:ℝ)*h≤_
    have b := mul_le_mul_of_nonneg_right hcov.le hn
    linarith [hh.2,hm.2]
  · change (m+ell)/2+1≤_
    have b := mul_le_mul_of_nonneg_right hl.le hn
    linarith [hj.2,hh.2,he.2]
  · change m/2+j+(n-m-ell)/2+1≤_
    have b := mul_le_mul_of_nonneg_right hr.le hn
    linarith [hj.2,hh.1,he.1]
  · change (n+j-h)/2+2≤_
    have b := mul_le_mul_of_nonneg_right hjoin.le hn
    linarith [hj.2,hh.1]

end AlteaLeanBridge
