import TapeAdapter
import WidthBudget
import StackStock

/-! Transfer a quasilinear stack-machine step estimate to the arithmetic
tariff used by the mixed-level solver. -/

namespace AlteaLeanBridge

open Filter Asymptotics
open DistinctSums DistinctSums.Executable DistinctSums.Executable.BitRAM
open DistinctSums.Executable.BitRAM.Arithmetic

private theorem positive_bits (x : ℕ) : 1≤bits x := Nat.succ_pos _

private theorem below_bits (x : ℕ) : x<2^(bits x) := by
  by_cases h : x=0
  · subst x; decide
  · exact (Nat.log2_lt h).mp (Nat.lt_succ_self _)

private theorem bits_from_lt {x k : ℕ} (hk : 0<k) (h : x<2^k) : bits x≤k := by
  by_cases hz : x=0
  · simpa [bits,hz] using Nat.succ_le_of_lt hk
  · exact Nat.succ_le_of_lt ((Nat.log2_lt hz).mpr h)

theorem binary_step_bound (n b C t : ℕ) (hb : 0<b) (hn : n≤2*b)
    (ht : t≤C*((n+1)*bits n)) : t≤6*C*bits b*b := by
  have hd : 1≤bits b := positive_bits _
  have hi : n<2^(bits b+1) := by
    rw [pow_succ,Nat.mul_comm]
    exact hn.trans_lt (Nat.mul_lt_mul_of_pos_left (below_bits b) (by decide))
  have hbits : bits n≤2*bits b := by
    have := bits_from_lt (by omega) hi
    omega
  calc
    _ ≤ C*((n+1)*bits n) := ht
    _ ≤ C*((3*b)*(2*bits b)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) hbits)
    _ = _ := by ring

private theorem log_le_bits (n : ℕ) (hn : 0<n) : Real.log n≤bits n := by
  have h : (n:ℝ)≤(2:ℝ)^bits n := by exact_mod_cast (below_bits n).le
  calc
    _ ≤ Real.log ((2:ℝ)^bits n) := Real.log_le_log (by exact_mod_cast hn) h
    _ = (bits n:ℝ)*Real.log 2 := Real.log_pow _ _
    _ ≤ (bits n:ℝ)*1 := mul_le_mul_of_nonneg_left
      (by have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2); linarith)
      (Nat.cast_nonneg _)
    _ = _ := mul_one _

/-- Replace an eventual real bound by an all-input integer tariff. The
finite prefix is included, so zero-length inputs are charged as well. -/
theorem uniform_step_tariff (time : ℕ → ℕ) (κ : ℝ) (hκ : 0≤κ)
    (ht : (fun n : ℕ => (time n:ℝ)) =O[atTop] (fun n : ℕ => (n:ℝ)*Real.log n^(1-κ))) :
    ∃ C : ℕ, ∀ n, time n≤C*((n+1)*bits n) := by
  obtain ⟨c,hc,h⟩ := ht.exists_pos
  let threshold := ⌈Real.exp 1⌉₊
  have hh := eventually_atTop.1 h.bound
  obtain ⟨N₀,hN₀⟩ := hh
  let N := max N₀ threshold
  let K := ⌈c⌉₊
  let F := ∑ i ∈ Finset.range N, time i
  refine ⟨K+F,?_⟩
  intro n
  have hbase : 1≤(n+1)*bits n :=
    Nat.mul_pos (Nat.succ_pos _) (positive_bits n)
  by_cases hn : N≤n
  · have hn₀ : N₀≤n := (le_max_left _ _).trans hn
    have ht₀ : threshold≤n := (le_max_right _ _).trans hn
    have hlarge : Real.exp 1≤(n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast ht₀)
    have hpos := (Real.exp_pos 1).trans_le hlarge
    have hnpos : 0<n := by exact_mod_cast hpos
    have hg : 1≤Real.log (n:ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos _) hlarge
    have hpower : Real.log (n:ℝ)^(1-κ)≤Real.log n := by
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le hg (show 1-κ≤1 by linarith))
    have hm : (0:ℝ)≤(n:ℝ)*Real.log (n:ℝ)^(1-κ) := by
      exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by linarith) _)
    have hnrm := hN₀ n hn₀
    have hu : (time n:ℝ)≤c*((n:ℝ)*Real.log (n:ℝ)^(1-κ)) := by
      have htime : (0:ℝ)≤(time n:ℝ) := Nat.cast_nonneg _
      simpa only [Real.norm_eq_abs,abs_of_nonneg htime,abs_of_nonneg hm] using hnrm
    have hcK : c≤(K:ℝ) := Nat.le_ceil c
    have htarget : (time n:ℝ)≤(K:ℝ)*(((n:ℝ)+1)*(bits n:ℝ)) := by
      refine hu.trans (mul_le_mul hcK ?_ hm (Nat.cast_nonneg _))
      exact mul_le_mul (by linarith) (hpower.trans (log_le_bits n hnpos))
        (by positivity : 0≤Real.log (n:ℝ)^(1-κ)) (by positivity)
    have hNat : time n≤K*((n+1)*bits n) := by exact_mod_cast htarget
    exact hNat.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  · have ha : time n≤F := Finset.single_le_sum (fun i _ => Nat.zero_le (time i))
      (Finset.mem_range.mpr (by omega : n<N))
    exact ha.trans ((Nat.le_add_left F K).trans (by simpa using Nat.mul_le_mul_left (K+F) hbase))

/-- Max operand width bounds input and product-output traffic for the codec. -/
structure CodecLengths (e : MulCodec) where
  inputBound : ∀ x y b, x<2^b → y<2^b → (e.input (x,y)).length≤2*b
  outputBound : ∀ x b, x<2^b → (e.output x).length≤b

/-- Polynomial natural tariff for a charged near-linear tape execution. -/
def tapeTariff (r : SimulationTariff) (C b : ℕ) : ℕ :=
  if b=0 then r.perTransition*C
  else (6*r.perTransition*C+2*r.perInputBit+2*r.perOutputBit)*(bits b)*b

theorem tape_tariff_mono (r : SimulationTariff) (C : ℕ) : Monotone (tapeTariff r C) := by
  intro a b hab
  have h : bits a≤bits b := bits_from_lt (positive_bits b) (hab.trans_lt (below_bits b))
  by_cases hz : a=0
  · by_cases hB : b=0
    · simp [tapeTariff,hz,hB]
    · have hB' : 1≤b := Nat.pos_of_ne_zero hB
      simp only [tapeTariff,hz,ite_eq_left,ite_eq_right hB]
      have hs : r.perTransition*C≤6*r.perTransition*C+2*r.perInputBit+2*r.perOutputBit := by
        rw [show 6*r.perTransition*C=6*(r.perTransition*C) by ring]
        omega
      have hc : 1≤bits b*b := Nat.mul_pos (positive_bits _) hB'
      have hd := Nat.mul_le_mul_left (6*r.perTransition*C+2*r.perInputBit+2*r.perOutputBit) hc
      rw [Nat.mul_one] at hd
      exact hs.trans (by simpa only [Nat.mul_assoc] using hd)
  · have hb : b≠0 := by omega
    simp only [tapeTariff,ite_eq_right hz,ite_eq_right hb]
    gcongr

theorem tape_tariff_bound {e : MulCodec} (lengths : CodecLengths e) (r : SimulationTariff)
    (m : MulMachine e) (C : ℕ) (hm : ∀ n, m.time n≤C*((n+1)*bits n)) :
    (tapeMultiplier r m).Bounded (tapeTariff r C) := by
  intro x y b hx hy
  by_cases hz : b=0
  · subst b
    have hX : x=0 := by simpa using hx
    have hY : y=0 := by simpa using hy
    subst x y
    have hI := lengths.inputBound 0 0 0 (by decide) (by decide)
    have hO := lengths.outputBound 0 0 (by decide)
    have hI' : (e.input (0,0)).length=0 := by omega
    have hO' : (e.output (0*0)).length=0 := by simpa using Nat.eq_zero_of_le_zero hO
    have hrun := tape_multiplier_time r m 0 0
    rw [hI',hO'] at hrun
    have h0 := hm 0
    simp [tapeTariff] at hrun ⊢
    exact hrun.trans (Nat.mul_le_mul_left _ (by simpa [bits] using h0))
  · let n := (e.input (x,y)).length
    let D := bits b
    have hb : 1≤b := Nat.pos_of_ne_zero hz
    have hD : 1≤D := positive_bits _
    have hn : n≤2*b := lengths.inputBound x y b hx hy
    have hn' : n+1≤3*b := by omega
    have hN : n<2^(D+1) := by
      rw [pow_succ,Nat.mul_comm]
      exact hn.trans_lt (Nat.mul_lt_mul_of_pos_left (below_bits b) (by decide))
    have hbits : bits n≤D+1 := bits_from_lt (by omega) hN
    have htime : m.time n≤6*C*D*b := by
      calc
        _ ≤ C*((n+1)*bits n) := hm n
        _ ≤ C*((3*b)*(2*D)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hn' (by omega))
        _ = _ := by ring
    have hprod : x*y<2^(2*b) := by
      rw [two_mul,pow_add]
      exact (Nat.mul_le_mul_right _ hx.le).trans_lt
        (Nat.mul_lt_mul_of_pos_left hy (by positivity))
    have hout := lengths.outputBound (x*y) (2*b) hprod
    have hrun := tape_multiplier_time r m x y
    change ((tapeMultiplier r m).run x y).2≤
      r.perTransition*m.time n+r.perInputBit*n+r.perOutputBit*(e.output (x*y)).length at hrun
    refine hrun.trans ?_
    simp only [tapeTariff,ite_eq_right hz]
    calc
      _ ≤ r.perTransition*(6*C*D*b)+r.perInputBit*(2*b)+r.perOutputBit*(2*b) :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ htime) (Nat.mul_le_mul_left _ hn))
          (Nat.mul_le_mul_left _ hout)
      _ ≤ r.perTransition*(6*C*D*b)+r.perInputBit*(2*D*b)+r.perOutputBit*(2*D*b) := by
        have hh : 2*b≤2*D*b := by
          simpa using Nat.mul_le_mul_right b (Nat.mul_le_mul_left 2 hD)
        exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left r.perInputBit hh) _)
          (Nat.mul_le_mul_left r.perOutputBit hh)
      _ = _ := by change _=(6*r.perTransition*C+2*r.perInputBit+2*r.perOutputBit)*D*b; ring

/-- Stack offsets and one-past-end pointers fit in logarithmically many
bits, even when every machine command could push to the same stack. -/
theorem stack_addresses_fit_with_slack (m : Turing.FinTM2) (input : List (m.Γ m.k₀))
    (b C t slack : ℕ) (hb : 0<b) (hin : input.length≤2*b)
    (ht : t+slack≤C*((input.length+1)*bits input.length))
    (cfg : m.Cfg)
    (hrun : (fun s => Option.bind s m.step)^[t] (some (Turing.initList m input))=some cfg)
    (j : m.K) :
    (cfg.stk j).length+slack*commandBudget m < 2^(2*bits b+bits (2+6*C*commandBudget m)) := by
  let d := bits b
  let k := 2+6*C*commandBudget m
  have hd : 1≤d := positive_bits _
  have hin' : input.length+1≤3*b := by omega
  have hi : input.length<2^(d+1) := by
    rw [pow_succ,Nat.mul_comm]
    exact hin.trans_lt (Nat.mul_lt_mul_of_pos_left (below_bits b) (by decide))
  have hbits : bits input.length≤2*d := by
    have := bits_from_lt (by omega) hi
    omega
  have ht' : t+slack≤6*C*d*b := calc
    _ ≤ C*((input.length+1)*bits input.length) := ht
    _ ≤ C*((3*b)*(2*d)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hin' hbits)
    _ = _ := by ring
  have hl := tape_depth m input t cfg hrun j
  have hdb : d*b<2^d*2^d :=
    Nat.mul_lt_mul_of_le_of_lt (Nat.lt_two_pow_self.le) (below_bits b) (by omega)
  calc
    (cfg.stk j).length+slack*commandBudget m ≤ input.length+(t+slack)*commandBudget m := by
      rw [Nat.add_mul,← Nat.add_assoc]
      exact Nat.add_le_add_right hl _
    _ ≤ 2*b+(6*C*d*b)*commandBudget m :=
      Nat.add_le_add hin (Nat.mul_le_mul_right _ ht')
    _ ≤ 2*(d*b)+(6*C*d*b)*commandBudget m := by
      have h := Nat.mul_le_mul_right b (Nat.mul_le_mul_left 2 hd)
      rw [Nat.mul_one,Nat.mul_assoc] at h
      exact Nat.add_le_add_right h _
    _ = k*(d*b) := by dsimp only [k]; ring
    _ < 2^(bits k)*(2^d*2^d) :=
      Nat.mul_lt_mul_of_le_of_lt (below_bits k).le hdb (Nat.two_pow_pos _)
    _ = 2^(2*d+bits k) := by rw [← pow_add,← pow_add]; congr 1; omega

theorem stack_addresses_fit (m : Turing.FinTM2) (input : List (m.Γ m.k₀))
    (b C t : ℕ) (hb : 0<b) (hin : input.length≤2*b)
    (ht : t≤C*((input.length+1)*bits input.length))
    (cfg : m.Cfg)
    (hrun : (fun s => Option.bind s m.step)^[t] (some (Turing.initList m input))=some cfg)
    (j : m.K) :
    (cfg.stk j).length < 2^(2*bits b+bits (2+6*C*commandBudget m)) := by
  simpa using stack_addresses_fit_with_slack m input b C t 0 hb hin (by simpa using ht) cfg hrun j

/-- Also charge one address-width factor to every counted operation.
Fixed coefficients in the widths and on each command belong in the
simulation constants. -/
def indexedTapeMultiplier {e : MulCodec} (r : SimulationTariff) (m : MulMachine e) :
    Multiplier where
  run x y :=
    let result := (tapeMultiplier r m).run x y
    (result.1,bits (max (Nat.size x) (Nat.size y))*result.2)
  correct := (tapeMultiplier r m).correct

def indexedTapeTariff (r : SimulationTariff) (C b : ℕ) : ℕ := bits b*tapeTariff r C b

theorem bits_mono : Monotone bits :=
  fun _ b h => bits_from_lt (positive_bits b) (h.trans_lt (below_bits b))

theorem indexed_tape_tariff_mono (r : SimulationTariff) (C : ℕ) :
    Monotone (indexedTapeTariff r C) :=
  fun _ _ h => Nat.mul_le_mul (bits_mono h) (tape_tariff_mono r C h)

theorem indexed_tape_tariff_bound {e : MulCodec} (r : SimulationTariff) (m : MulMachine e)
    (C : ℕ) (hm : (tapeMultiplier r m).Bounded (tapeTariff r C)) :
    (indexedTapeMultiplier r m).Bounded (indexedTapeTariff r C) := by
  intro x y b hx hy
  change bits (max (Nat.size x) (Nat.size y))*((tapeMultiplier r m).run x y).2 ≤
    bits b*tapeTariff r C b
  have h := max_le (Nat.size_le.mpr hx) (Nat.size_le.mpr hy)
  exact Nat.mul_le_mul (bits_mono h) (hm x y b hx hy)

end AlteaLeanBridge
