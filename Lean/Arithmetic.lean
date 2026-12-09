import DistinctSums

/-! Executable unsigned arithmetic under the linear bit-operation tariff.
Multiplication is a parameter of the fixed-point quotient routine. -/

namespace DistinctSums.Executable.BitRAM

namespace Arithmetic

/-- Storage width, including a bit for zero. -/
def bits (x : ℕ) : ℕ := x.log2+1

private theorem bits_pos (x : ℕ) : 0<bits x := Nat.succ_pos _

private theorem fits_bits (x : ℕ) : x<2^bits x := by
  by_cases h : x=0
  · subst x
    decide
  · exact (Nat.log2_lt h).mp (Nat.lt_succ_self _)

private theorem bits_le_of_fit {x b : ℕ} (hb : 0<b) (h : x<2^b) : bits x≤b := by
  by_cases hz : x=0
  · simpa [bits,hz] using hb
  · exact Nat.succ_le_of_lt ((Nat.log2_lt hz).mpr h)

/-- A certified multiplication subroutine and its own counted cost. -/
structure Multiplier where
  run : ℕ → ℕ → ℕ × ℕ
  correct : ∀ x y, (run x y).1=x*y

def Multiplier.Bounded (m : Multiplier) (tariff : ℕ → ℕ) : Prop :=
  ∀ x y b, x<2^b → y<2^b → (m.run x y).2≤tariff b

private def distance (x y : ℕ) : ℕ := if x<y then y-x else x-y

private theorem distance_lt {a b base : ℕ} (ha : a<base) (hb : b<base) :
    distance a b<base := by
  unfold distance
  split <;> omega

/-- Karatsuba's middle term with unsigned differences. This keeps all
three recursive pairs within the half-width. -/
private def crossTerm (a₀ a₁ b₀ b₁ z₀ z₁ d : ℕ) : ℕ :=
  if (a₁<a₀) ↔ (b₁<b₀) then z₀+z₁-d else z₀+z₁+d

private theorem cross_term_exact (a₀ a₁ b₀ b₁ : ℕ) :
    crossTerm a₀ a₁ b₀ b₁ (a₀*b₀) (a₁*b₁) (distance a₁ a₀*distance b₁ b₀)=
      a₀*b₁+a₁*b₀ := by
  by_cases ha : a₁<a₀ <;> by_cases hb : b₁<b₀
  · have hs : (a₁<a₀) ↔ (b₁<b₀) := by simp [ha,hb]
    simp only [crossTerm,distance,if_pos ha,if_pos hb,if_pos hs]
    have h := Nat.sub_add_cancel ha.le
    have k := Nat.sub_add_cancel hb.le
    have hprod : (a₀-a₁)*(b₀-b₁)+(a₀*b₁+a₁*b₀)=a₀*b₀+a₁*b₁ := by
      conv_rhs => rw [← h,← k]
      calc
        _ = (a₀-a₁)*(b₀-b₁)+((a₀-a₁)+a₁)*b₁+a₁*((b₀-b₁)+b₁) := by
          rw [h,k]; ring
        _ = _ := by ring
    omega
  · have hb' := Nat.le_of_not_gt hb
    simp [crossTerm,distance,ha,hb]
    have h := Nat.sub_add_cancel ha.le
    have k := Nat.sub_add_cancel hb'
    calc
      _ = ((a₀-a₁)+a₁)*b₀+a₁*((b₁-b₀)+b₀)+(a₀-a₁)*(b₁-b₀) := by rw [h,k]
      _ = ((a₀-a₁)+a₁)*((b₁-b₀)+b₀)+a₁*b₀ := by ring
      _ = _ := by rw [h,k]
  · have ha' := Nat.le_of_not_gt ha
    simp [crossTerm,distance,ha,hb]
    have h := Nat.sub_add_cancel ha'
    have k := Nat.sub_add_cancel hb.le
    calc
      _ = a₀*((b₀-b₁)+b₁)+((a₁-a₀)+a₀)*b₁+(a₁-a₀)*(b₀-b₁) := by rw [h,k]
      _ = a₀*b₁+((a₁-a₀)+a₀)*((b₀-b₁)+b₁) := by ring
      _ = _ := by rw [h,k]
  · have hs : (a₁<a₀) ↔ (b₁<b₀) := by simp [ha,hb]
    simp only [crossTerm,distance,if_neg ha,if_neg hb,if_pos hs]
    have h := Nat.sub_add_cancel (Nat.le_of_not_gt ha)
    have k := Nat.sub_add_cancel (Nat.le_of_not_gt hb)
    have hprod : (a₁-a₀)*(b₁-b₀)+(a₀*b₁+a₁*b₀)=a₀*b₀+a₁*b₁ := by
      conv_rhs => rw [← h,← k]
      calc
        _ = (a₁-a₀)*(b₁-b₀)+(a₀*((b₁-b₀)+b₀)+((a₁-a₀)+a₀)*b₀) := by rw [h,k]
        _ = _ := by ring
    omega

/-- The slot width is 2^depth. Splits use shifts and a low-bit mask.
The linear bit-work charge covers the fixed splitting, difference, and
recombination operations on values of at most four half-widths plus two bits. -/
private def karatsubaRun : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, x, y => (if x=0 then 0 else y,16)
  | depth+1, x, y =>
    let k := 1 <<< depth
    let lowMask := (1 <<< k)-1
    let a₀ := x &&& lowMask
    let a₁ := x >>> k
    let b₀ := y &&& lowMask
    let b₁ := y >>> k
    let lo := karatsubaRun depth a₀ b₀
    let hi := karatsubaRun depth a₁ b₁
    let mid := karatsubaRun depth (distance a₁ a₀) (distance b₁ b₀)
    let cross := crossTerm a₀ a₁ b₀ b₁ lo.1 hi.1 mid.1
    (lo.1+(cross <<< k)+(hi.1 <<< (k+k)),lo.2+hi.2+mid.2+128*k)

private theorem karatsuba_run_correct (depth x y : ℕ)
    (hx : x<2^(2^depth)) (hy : y<2^(2^depth)) :
    (karatsubaRun depth x y).1=x*y := by
  induction depth generalizing x y with
  | zero =>
    have he : x=0 ∨ x=1 := by norm_num at hx; omega
    rcases he with rfl|rfl <;> simp [karatsubaRun]
  | succ depth ih =>
    let k := (2:ℕ)^depth
    let b := (2:ℕ)^k
    let x₀ := x%b
    let y₀ := y%b
    let x₁ := x/b
    let y₁ := y/b
    have hb : 0<b := by dsimp [b]; positivity
    have hk : 2^(depth+1)=k+k := by dsimp [k]; rw [pow_succ]; omega
    have hXX : x<b*b := by rw [← pow_add,← hk]; exact hx
    have hYY : y<b*b := by rw [← pow_add,← hk]; exact hy
    have hxl : x₀<b := Nat.mod_lt _ hb
    have hyl : y₀<b := Nat.mod_lt _ hb
    have hxh : x₁<b := (Nat.div_lt_iff_lt_mul hb).mpr hXX
    have hyh : y₁<b := (Nat.div_lt_iff_lt_mul hb).mpr hYY
    have hlo := ih x₀ y₀ hxl hyl
    have hhi := ih x₁ y₁ hxh hyh
    have hm := ih (distance x₁ x₀) (distance y₁ y₀)
      (distance_lt hxh hxl) (distance_lt hyh hyl)
    simp only [karatsubaRun,Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow]
    change (karatsubaRun depth x₀ y₀).1+
      crossTerm x₀ x₁ y₀ y₁ (karatsubaRun depth x₀ y₀).1 (karatsubaRun depth x₁ y₁).1
        (karatsubaRun depth (distance x₁ x₀) (distance y₁ y₀)).1*b+
      (karatsubaRun depth x₁ y₁).1*2^(k+k)=x*y
    rw [hlo,hhi,hm,cross_term_exact,pow_add]
    calc
      _ = (x₀+b*x₁)*(y₀+b*y₁) := by dsimp only [b]; ring
      _ = _ := by rw [show x₀+b*x₁=x from Nat.mod_add_div _ _,
          show y₀+b*y₁=y from Nat.mod_add_div _ _]

/-- The exact recurrence in the bit-work model charges three half-width
products and linear glue. -/
private theorem karatsuba_run_cost (depth x y : ℕ) :
    (karatsubaRun depth x y).2+128*2^depth=144*3^depth := by
  induction depth generalizing x y with
  | zero => simp [karatsubaRun]
  | succ depth ih =>
    simp only [karatsubaRun,Nat.one_shiftLeft,pow_succ]
    have ha := ih (x &&& ((1 <<< (2^depth))-1)) (y &&& ((1 <<< (2^depth))-1))
    have hb := ih (x >>> (2^depth)) (y >>> (2^depth))
    have hc := ih (distance (x >>> (2^depth)) (x &&& ((1 <<< (2^depth))-1)))
      (distance (y >>> (2^depth)) (y &&& ((1 <<< (2^depth))-1)))
    simp only [Nat.one_shiftLeft] at ha hc
    rw [show 128*(2^depth*2)=256*2^depth by ring,show 144*(3^depth*3)=432*3^depth by ring]
    omega

/-- Includes the initial bit-length scans and the binary parameter setup. -/
def karatsuba (x y : ℕ) : ℕ × ℕ :=
  let b := max (bits x) (bits y)
  let k := Nat.clog 2 b
  let r := karatsubaRun k x y
  (r.1,r.2+16*b)

theorem karatsuba_correct (x y : ℕ) : (karatsuba x y).1=x*y := by
  let b := max (bits x) (bits y)
  have hb := Nat.le_pow_clog (by decide : 1<(2:ℕ)) b
  exact karatsuba_run_correct _ x y
    ((fits_bits x).trans_le (Nat.pow_le_pow_right (by decide) ((le_max_left _ _).trans hb)))
    ((fits_bits y).trans_le (Nat.pow_le_pow_right (by decide) ((le_max_right _ _).trans hb)))

def karatsubaMultiplier : Multiplier := ⟨karatsuba,karatsuba_correct⟩

/-- Discrete subquadratic bound, with ceiling-log rounding of the input. -/
def karatsubaTariff (b : ℕ) : ℕ := 144*3^(Nat.clog 2 b)+16*b

theorem karatsuba_bounded : karatsubaMultiplier.Bounded karatsubaTariff := by
  intro x y b hx hy
  by_cases hb : 0<b
  · let w := max (bits x) (bits y)
    have hw : w≤b := max_le (bits_le_of_fit hb hx) (bits_le_of_fit hb hy)
    have hc := karatsuba_run_cost (Nat.clog 2 w) x y
    have hcost : (karatsubaRun (Nat.clog 2 w) x y).2≤144*3^(Nat.clog 2 b) :=
      (by omega : (karatsubaRun (Nat.clog 2 w) x y).2≤144*3^(Nat.clog 2 w)).trans
        (Nat.mul_le_mul_left 144 (Nat.pow_le_pow_right (by decide)
          (Nat.clog_mono_right 2 hw)))
    exact Nat.add_le_add hcost (Nat.mul_le_mul_left 16 hw)
  · have hzero : b=0 := by omega
    subst b
    have hX : x=0 := by simpa using hx
    have hY : y=0 := by simpa using hy
    subst x
    subst y
    decide


/-! Fixed-precision Newton quotient and remainder. A small initial
reciprocal table is encoded by a single branch. Square-error bounds use
integer inequalities and include the rounding after every multiplication. -/

def reciprocalPrecision (b : ℕ) : ℕ := 4*b+8
def reciprocalScale (b : ℕ) : ℕ := 1 <<< reciprocalPrecision b
def divisionWorkspace (b : ℕ) : ℕ := reciprocalPrecision b+2
def divisionGlue (b : ℕ) : ℕ := 64*(reciprocalPrecision b+4)
def divisionRounds (b : ℕ) : ℕ := bits b+1

private theorem scale_eq (b : ℕ) : reciprocalScale b=2^reciprocalPrecision b :=
  Nat.one_shiftLeft _

private theorem scale_pos (b : ℕ) : 0<reciprocalScale b := by rw [scale_eq]; positivity

private def initialReciprocal (b d : ℕ) : ℕ :=
  let base := 1 <<< bits d
  let u := 1 <<< (reciprocalPrecision b-(bits d+2))
  let four := u <<< 2
  if base+base+base≤d <<< 2 then four else four+u

private theorem initial_reciprocal_bound (b d : ℕ) (hd : 0<d) (hD : d<2^b) :
    let S := reciprocalScale b
    let r := initialReciprocal b d
    d*r≤S ∧ 8*(S-d*r)≤3*S := by
  let D := (2:ℕ)^bits d
  let u := (2:ℕ)^(reciprocalPrecision b-(bits d+2))
  have hb : 0<b := by
    by_contra! h
    have hb : b=0 := by omega
    subst b
    simp at hD
    omega
  have hbits : bits d≤b := bits_le_of_fit hb hD
  have hP : bits d+2≤reciprocalPrecision b := by unfold reciprocalPrecision; omega
  have hS : reciprocalScale b=4*(D*u) := by
    rw [scale_eq]
    calc
      _ = (2:ℕ)^(bits d+2+(reciprocalPrecision b-(bits d+2))) := by
        rw [Nat.add_sub_of_le hP]
      _ = _ := by unfold D u; rw [pow_add,pow_add]; norm_num; ring
  have ulo : D*u≤2*(d*u) := by
    have hh := Nat.mul_le_mul_right (2*u) (Nat.log2_self_le hd.ne')
    unfold D bits
    rw [pow_succ]
    nlinarith only [hh]
  have uhi : d*u≤D*u := Nat.mul_le_mul_right u (fits_bits d).le
  simp only [initialReciprocal,Nat.shiftLeft_eq,one_mul]
  change d*(if D+D+D≤d*2^2 then u*2^2 else u*2^2+u)≤_ ∧ _
  by_cases h : 3*D≤4*d
  · have hcmp : D+D+D≤d*2^2 := by norm_num; omega
    have hh : 3*(D*u)≤4*(d*u) := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right u h
    rw [if_pos hcmp,hS]
    have he : d*(u*2^2)=4*(d*u) := by norm_num; ring
    rw [he]
    omega
  · have hcmp : ¬D+D+D≤d*2^2 := by norm_num; omega
    have hh := Nat.mul_le_mul_right u (show 4*d≤3*D by omega)
    rw [Nat.mul_assoc,Nat.mul_assoc] at hh
    rw [if_neg hcmp,hS]
    have he : d*(u*2^2+u)=5*(d*u) := by norm_num; ring
    rw [he]
    omega

private def newtonStep (m : Multiplier) (b d r : ℕ) : ℕ × ℕ :=
  let S := reciprocalScale b
  let product := m.run d r
  let update := m.run r (S+S-product.1)
  (update.1 >>> reciprocalPrecision b,product.2+update.2+divisionGlue b)

private theorem newton_step_value (m : Multiplier) (b d r : ℕ) :
    (newtonStep m b d r).1=r*(2*reciprocalScale b-d*r)/reciprocalScale b := by
  simp only [newtonStep,m.correct,Nat.shiftRight_eq_div_pow,scale_eq,two_mul]

private theorem division_interval (x d : ℕ) (hd : 0<d) :
    d*(x/d)≤x ∧ x<d*(x/d+1) := by
  have h := Nat.mod_add_div x d
  have r := Nat.mod_lt x hd
  rw [Nat.mul_add,Nat.mul_one]
  omega

/-- The exact Newton residual bounds, including the downward rounding error. -/
private theorem newton_error (m : Multiplier) (b d r : ℕ)
    (h : d*r≤reciprocalScale b) :
    let S := reciprocalScale b
    let e := S-d*r
    let next := (newtonStep m b d r).1
    d*next≤S ∧ S*(S-d*next)≤e*e+S*d := by
  let S := reciprocalScale b
  let e := S-d*r
  let q := (newtonStep m b d r).1
  let A := d*r
  let X := r*(2*S-d*r)
  have hE : A+e=S := Nat.add_sub_of_le h
  have hX : d*X+e*e=S*S := by
    have hx : 2*S-d*r=S+e := by change 2*S-A=S+e; dsimp only [e]; omega
    have hw : d*X=A*(S+e) := by dsimp only [X,A]; rw [hx,Nat.mul_assoc]
    rw [hw,← hE]
    ring
  have hq : q=X/S := newton_step_value m b d r
  obtain ⟨hl,hu⟩ := division_interval X S (scale_pos b)
  rw [← hq] at hl hu
  have hlow : S*(d*q)≤S*S := by
    calc
      _ = d*(S*q) := by ring
      _ ≤ d*X := Nat.mul_le_mul_left d hl
      _ ≤ S*S := by omega
  have hb : d*q≤S := Nat.le_of_mul_le_mul_left hlow (scale_pos b)
  have hup : d*X≤S*(d*q)+S*d := by
    calc
      _ ≤ d*(S*(q+1)) := Nat.mul_le_mul_left d hu.le
      _ = _ := by ring
  have hsum : S*(S-d*q)+S*(d*q)=S*S := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hb]
  change d*q≤S ∧ S*(S-d*q)≤e*e+S*d
  exact ⟨hb,by omega⟩

private theorem first_newton_precision (m : Multiplier) (b d : ℕ) (hd : 0<d) (hD : d<2^b) :
    let S := reciprocalScale b
    let r := (newtonStep m b d (initialReciprocal b d)).1
    d*r≤S ∧ 4*(S-d*r)≤S := by
  let S := reciprocalScale b
  let e := S-d*initialReciprocal b d
  let r := (newtonStep m b d (initialReciprocal b d)).1
  obtain ⟨hinit,herror⟩ := initial_reciprocal_bound b d hd hD
  obtain ⟨hb,he⟩ := newton_error m b d (initialReciprocal b d) hinit
  change d*r≤S at hb
  change 8*e≤3*S at herror
  change S*(S-d*r)≤e*e+S*d at he
  have hsize : 64*d≤S := by
    calc
      _ ≤ 64*2^b := Nat.mul_le_mul_left _ hD.le
      _ = (2:ℕ)^(6+b) := by rw [pow_add]; norm_num
      _ ≤ _ := by
        change _≤reciprocalScale b
        rw [scale_eq]
        apply Nat.pow_le_pow_right (by decide)
        unfold reciprocalPrecision
        omega
  have hsq := Nat.mul_le_mul herror herror
  have hf : S*(64*(S-d*r))≤S*(16*S) := by
    calc
      _ = 64*(S*(S-d*r)) := by ring
      _ ≤ 64*(e*e+S*d) := Nat.mul_le_mul_left 64 he
      _ = (8*e)*(8*e)+S*(64*d) := by ring
      _ ≤ (3*S)*(3*S)+S*S := Nat.add_le_add hsq (Nat.mul_le_mul_left _ hsize)
      _ = S*(10*S) := by ring
      _ ≤ _ := Nat.mul_le_mul_left S (by omega)
  change d*r≤S ∧ 4*(S-d*r)≤S
  exact ⟨hb,by have hh := Nat.le_of_mul_le_mul_left hf (scale_pos b); omega⟩

private theorem newton_precision_step (m : Multiplier) (b d r k k' : ℕ)
    (hD : d<2^b) (hr : d*r≤reciprocalScale b)
    (hk₀ : 1≤k) (hk : k≤b+1) (hk' : k'≤2*k-1)
    (he : 2^k*(reciprocalScale b-d*r)≤reciprocalScale b) :
    let S := reciprocalScale b
    let r' := (newtonStep m b d r).1
    d*r'≤S ∧ 2^k'*(S-d*r')≤S := by
  let S := reciprocalScale b
  let e := S-d*r
  let next := (newtonStep m b d r).1
  let Q := (2:ℕ)^k
  obtain ⟨hnext,her⟩ := newton_error m b d r hr
  change S*(S-d*next)≤e*e+S*d at her
  have hscale : Q*Q*d≤S := by
    calc
      _ ≤ Q*Q*2^b := Nat.mul_le_mul_left _ hD.le
      _ = (2:ℕ)^(k+k+b) := by dsimp [Q]; rw [pow_add,pow_add]
      _ ≤ _ := by
        change _≤reciprocalScale b
        rw [scale_eq]
        apply Nat.pow_le_pow_right (by decide)
        unfold reciprocalPrecision
        omega
  have hscaled : S*(Q*Q*(S-d*next))≤S*(2*S) := by
    calc
      _ = Q*Q*(S*(S-d*next)) := by ring
      _ ≤ Q*Q*(e*e+S*d) := Nat.mul_le_mul_left _ her
      _ = (Q*e)*(Q*e)+S*(Q*Q*d) := by ring
      _ ≤ S*S+S*S := Nat.add_le_add (Nat.mul_le_mul he he) (Nat.mul_le_mul_left _ hscale)
      _ = _ := by ring
  have hres := Nat.le_of_mul_le_mul_left hscaled (scale_pos b)
  have hQ : Q*Q=2*2^(2*k-1) := by
    dsimp [Q]
    rw [← pow_add,← pow_succ']
    congr 1
    omega
  rw [hQ,Nat.mul_assoc] at hres
  have hc : (2:ℕ)^(2*k-1)*(S-d*next)≤S := by omega
  exact ⟨hnext,(Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hk')).trans hc⟩


private def iterateReciprocal (m : Multiplier) (b d : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, r => (r,0)
  | t+1, r =>
    let next := newtonStep m b d r
    let rest := iterateReciprocal m b d t next.1
    (rest.1,next.2+rest.2)

private def inverse (m : Multiplier) (b d : ℕ) : ℕ × ℕ :=
  let first := newtonStep m b d (initialReciprocal b d)
  let next := iterateReciprocal m b d (bits b) first.1
  (next.1,first.2+next.2)

private def accuracy (b t : ℕ) : ℕ := min (b+1) (2^t+1)

/-- The number of certified bits doubles minus one until it reaches b+1. -/
private theorem accuracy_step (b t : ℕ) :
    1≤accuracy b t ∧ accuracy b t≤b+1 ∧ accuracy b (t+1)≤2*accuracy b t-1 := by
  have hh : 0<(2:ℕ)^t := by positivity
  unfold accuracy
  rw [pow_succ]
  omega

private theorem iterate_precision (m : Multiplier) (b d fuel t r : ℕ)
    (hd : d<2^b) (hr : d*r≤reciprocalScale b)
    (he : 2^(accuracy b t)*(reciprocalScale b-d*r)≤reciprocalScale b) :
    let S := reciprocalScale b
    let result := (iterateReciprocal m b d fuel r).1
    d*result≤S ∧ 2^(accuracy b (t+fuel))*(S-d*result)≤S := by
  induction fuel generalizing t r with
  | zero => simpa only [iterateReciprocal,Nat.add_zero] using And.intro hr he
  | succ fuel ih =>
    let next := (newtonStep m b d r).1
    obtain ⟨hk,hk',hk''⟩ := accuracy_step b t
    obtain ⟨hr',he'⟩ := newton_precision_step m b d r
      (accuracy b t) (accuracy b (t+1)) hd hr hk hk' hk'' he
    simpa only [iterateReciprocal,show t+1+fuel=t+(fuel+1) by omega] using ih (t+1) next hr' he'

private theorem inverse_bound (m : Multiplier) (b d : ℕ) (hd : 0<d) (hD : d<2^b) :
    let S := reciprocalScale b
    let r := (inverse m b d).1
    d*r≤S ∧ 2^(b+1)*(S-d*r)≤S := by
  let first := (newtonStep m b d (initialReciprocal b d)).1
  have hb : 1≤b := by by_contra! h; interval_cases b; simp at hD; omega
  have hzero : accuracy b 0=2 := by unfold accuracy; simp [min_eq_right (show 2≤b+1 by omega)]
  have hend : accuracy b (bits b)=b+1 := min_eq_left (by have := fits_bits b; omega)
  obtain ⟨hfirst,he⟩ := first_newton_precision m b d hd hD
  have hstart : 2^(accuracy b 0)*(reciprocalScale b-d*first)≤reciprocalScale b := by
    simpa only [hzero,show (2:ℕ)^2=4 by decide] using he
  have h := iterate_precision m b d (bits b) 0 first hD hfirst hstart
  simpa only [inverse,Nat.zero_add,hend,first] using h

/-- The provisional quotient is within one of the true quotient. -/
private theorem approximate_quotient (b x d r : ℕ) (hd : 0<d) (hx : x<2^b)
    (hr : d*r≤reciprocalScale b)
    (he : 2^(b+1)*(reciprocalScale b-d*r)≤reciprocalScale b) :
    let S := reciprocalScale b
    let q := (x*r)/S
    d*q≤x ∧ x<d*(q+2) := by
  let S := reciprocalScale b
  let q := (x*r)/S
  let e := S-d*r
  have hS := scale_pos b
  obtain ⟨hlo,hhi⟩ := division_interval (x*r) S hS
  have hxe : x*e≤S := by
    refine (Nat.mul_le_mul_right e ?_).trans he
    exact hx.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ b))
  have hlow : S*(d*q)≤S*x := by
    calc
      _ = d*(S*q) := by ring
      _ ≤ d*(x*r) := Nat.mul_le_mul_left _ hlo
      _ = x*(d*r) := by ring
      _ ≤ x*S := Nat.mul_le_mul_left _ hr
      _ = _ := Nat.mul_comm _ _
  have heq : S*x=d*(x*r)+x*e := by
    have h : d*r+e=S := Nat.add_sub_of_le hr
    rw [← h]
    ring
  have hupper : S*x<S*(d*(q+2)) := by
    calc
      _ = d*(x*r)+x*e := heq
      _ < d*(S*(q+1))+x*e := Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hhi hd) _
      _ ≤ d*(S*(q+1))+S*d := Nat.add_le_add_left
        (hxe.trans (by simpa using Nat.mul_le_mul_left S hd)) _
      _ = _ := by ring
  exact ⟨Nat.le_of_mul_le_mul_left hlow hS,Nat.lt_of_mul_lt_mul_left hupper⟩

private def correctQuotient (d q r : ℕ) : ℕ × ℕ :=
  if d≤r then (q+1,r-d) else (q,r)

private theorem correct_quotient_spec (x d q : ℕ) (hd : 0<d) (hl : d*q≤x)
    (hu : x<d*(q+2)) :
    correctQuotient d q (x-d*q)=(x/d,x%d) := by
  have hh (z v : ℕ) (hv : v<d) (hx : v+d*z=x) : (z,v)=(x/d,x%d) := by
    rw [← hx, Nat.add_mul_div_left _ _ hd,Nat.add_mul_mod_self_left]
    simp [Nat.div_eq_of_lt hv,Nat.mod_eq_of_lt hv]
  by_cases h : d≤x-d*q
  · rw [correctQuotient,if_pos h]
    apply hh
    · rw [Nat.mul_add] at hu
      omega
    · rw [Nat.mul_succ]
      omega
  · rw [correctQuotient,if_neg h]
    exact hh _ _ (by omega) (Nat.sub_add_cancel hl)

/-- Exact quotient and remainder using the supplied multiplier. The guard
handles division by zero using Lean's natural-number convention, and returns
immediately if the dividend is smaller than the divisor. -/
def newtonQuotRem (m : Multiplier) (x d : ℕ) : (ℕ × ℕ) × ℕ :=
  let b := max (bits x) (bits d)
  if d=0 ∨ x<d then ((0,x),divisionGlue b) else
    let r := inverse m b d
    let q := m.run x r.1
    let z := q.1 >>> reciprocalPrecision b
    let used := m.run d z
    (correctQuotient d z (x-used.1),r.2+q.2+used.2+2*divisionGlue b)

theorem newton_quot_rem_correct (m : Multiplier) (x d : ℕ) :
    (newtonQuotRem m x d).1=(x/d,x%d) := by
  by_cases h : d=0 ∨ x<d
  · rcases h with hz|hlt
    · simp [newtonQuotRem,hz]
    · simp [newtonQuotRem,hlt,Nat.div_eq_of_lt hlt,Nat.mod_eq_of_lt hlt]
  · have hd : 0<d := by omega
    let b := max (bits x) (bits d)
    have hD := (fits_bits d).trans_le (Nat.pow_le_pow_right (by decide) (le_max_right (bits x) _))
    have hX := (fits_bits x).trans_le (Nat.pow_le_pow_right (by decide) (le_max_left _ (bits d)))
    obtain ⟨hr,he⟩ := inverse_bound m b d hd hD
    obtain ⟨hl,hu⟩ := approximate_quotient b x d (inverse m b d).1 hd hX hr he
    simp only [newtonQuotRem,if_neg h,Nat.shiftRight_eq_div_pow,m.correct]
    rw [scale_eq] at hl hu
    exact correct_quotient_spec x d _ hd hl hu

private theorem workspace_scale (b : ℕ) : 2*reciprocalScale b<2^divisionWorkspace b := by
  rw [scale_eq,divisionWorkspace,pow_add]
  have h : 0<(2:ℕ)^reciprocalPrecision b := by positivity
  norm_num
  omega

private theorem divisor_in_workspace (b d : ℕ) (hD : d<2^b) : d<2^divisionWorkspace b :=
  hD.trans_le (Nat.pow_le_pow_right (by decide) (by unfold divisionWorkspace reciprocalPrecision; omega))

private theorem newton_step_cost (m : Multiplier) (M : ℕ → ℕ) (hm : m.Bounded M)
    (b d r : ℕ) (hd : 0<d) (hD : d<2^b) (hr : d*r≤reciprocalScale b) :
    (newtonStep m b d r).2≤2*M (divisionWorkspace b)+divisionGlue b := by
  let S := reciprocalScale b
  have hrec : r≤S := by
    refine le_trans ?_ hr
    simpa using Nat.mul_le_mul_right r hd
  have hfit := workspace_scale b
  have h₀ := hm d r (divisionWorkspace b) (divisor_in_workspace b d hD)
    (hrec.trans_lt (by omega : S<2^divisionWorkspace b))
  have h₁ := hm r (S+S-(m.run d r).1) (divisionWorkspace b)
    (hrec.trans_lt (by omega : S<2^divisionWorkspace b)) (by omega)
  change (m.run d r).2+(m.run r (S+S-(m.run d r).1)).2+divisionGlue b≤_
  omega

private theorem iterate_cost (m : Multiplier) (M : ℕ → ℕ) (hm : m.Bounded M)
    (b d fuel r : ℕ) (hd : 0<d) (hD : d<2^b) (hr : d*r≤reciprocalScale b) :
    (iterateReciprocal m b d fuel r).2≤fuel*(2*M (divisionWorkspace b)+divisionGlue b) := by
  induction fuel generalizing r with
  | zero => simp [iterateReciprocal]
  | succ fuel ih =>
    have hs := newton_step_cost m M hm b d r hd hD hr
    have hv := (newton_error m b d r hr).1
    have ht := ih (newtonStep m b d r).1 hv
    change (newtonStep m b d r).2+(iterateReciprocal m b d fuel (newtonStep m b d r).1).2≤
      (fuel+1)*(2*M (divisionWorkspace b)+divisionGlue b)
    rw [Nat.add_mul,Nat.one_mul]
    exact (Nat.add_le_add hs ht).trans_eq (Nat.add_comm _ _)

private theorem inverse_cost (m : Multiplier) (M : ℕ → ℕ) (hm : m.Bounded M)
    (b d : ℕ) (hd : 0<d) (hD : d<2^b) :
    (inverse m b d).2≤divisionRounds b*(2*M (divisionWorkspace b)+divisionGlue b) := by
  let seed := initialReciprocal b d
  have hs := (initial_reciprocal_bound b d hd hD).1
  have ht := newton_step_cost m M hm b d seed hd hD hs
  have hv := (newton_error m b d seed hs).1
  have hh := iterate_cost m M hm b d (bits b) (newtonStep m b d seed).1 hd hD hv
  simp only [inverse,divisionRounds,Nat.add_mul,Nat.one_mul]
  exact (Nat.add_le_add ht hh).trans_eq (Nat.add_comm _ _)

/-- Uniform tariff for quotient/remainder. The two extra blocks include
initial setup, multiplication back by the divisor, and final correction. -/
def quotientTariff (M : ℕ → ℕ) (b : ℕ) : ℕ :=
  (divisionRounds b+2)*(2*M (divisionWorkspace b)+divisionGlue b)

theorem newton_quot_rem_bounded (m : Multiplier) (M : ℕ → ℕ) (hm : m.Bounded M)
    (hmono : Monotone M) (x d b : ℕ) (hx : x<2^b) (hd : d<2^b) (hb : 0<b) :
    (newtonQuotRem m x d).2≤quotientTariff M b := by
  let n := max (bits x) (bits d)
  let S := reciprocalScale n
  let work := divisionWorkspace n
  have hfit : n≤b := max_le (bits_le_of_fit hb hx) (bits_le_of_fit hb hd)
  have hw : divisionWorkspace n≤divisionWorkspace b := by unfold divisionWorkspace reciprocalPrecision; omega
  have hg : divisionGlue n≤divisionGlue b := by unfold divisionGlue reciprocalPrecision; omega
  have hr : divisionRounds n≤divisionRounds b := by
    unfold divisionRounds
    have hN : n<2^bits b := hfit.trans_lt (fits_bits b)
    have h := bits_le_of_fit (bits_pos b) hN
    omega
  have htar : quotientTariff M n≤quotientTariff M b := by
    unfold quotientTariff
    have hm' := hmono hw
    gcongr
  refine le_trans ?_ htar
  by_cases h : d=0 ∨ x<d
  · simp only [newtonQuotRem,if_pos h]
    change divisionGlue n≤quotientTariff M n
    unfold quotientTariff
    have hop : divisionGlue n≤2*M (divisionWorkspace n)+divisionGlue n := by omega
    refine hop.trans ?_
    simpa using Nat.mul_le_mul_right (2*M (divisionWorkspace n)+divisionGlue n)
      (show 1≤divisionRounds n+2 by omega)
  · let r := inverse m n d
    let z := (m.run x r.1).1 >>> reciprocalPrecision n
    have hpos : 0<d := by omega
    have hD := (fits_bits d).trans_le (Nat.pow_le_pow_right (by decide) (le_max_right (bits x) _))
    have hX := (fits_bits x).trans_le (Nat.pow_le_pow_right (by decide) (le_max_left _ (bits d)))
    obtain ⟨hvalid,he⟩ := inverse_bound m n d hpos hD
    have hi := inverse_cost m M hm n d hpos hD
    have hrec : r.1≤S := by
      refine le_trans ?_ hvalid
      simpa using Nat.mul_le_mul_right r.1 hpos
    have hQ : z=x*r.1/S := by simp only [z,Nat.shiftRight_eq_div_pow,scale_eq,S,m.correct]
    have hz : d*z≤x := by rw [hQ]; exact (approximate_quotient n x d r.1 hpos hX hvalid he).1
    have hZX : z≤x := (by simpa using Nat.mul_le_mul_right z hpos : z≤d*z).trans hz
    have hXW := divisor_in_workspace n x hX
    have hDW := divisor_in_workspace n d hD
    have hwork := workspace_scale n
    change 2*S<2^work at hwork
    have hc := hm x r.1 work hXW (hrec.trans_lt (by omega : S<2^work))
    have hback := hm d z work hDW (hZX.trans_lt hXW)
    simp only [newtonQuotRem,if_neg h,quotientTariff,Nat.add_mul]
    change r.2+(m.run x r.1).2+(m.run d z).2+2*divisionGlue n≤_
    change r.2≤_ at hi
    change (m.run x r.1).2≤M (divisionWorkspace n) at hc
    change (m.run d z).2≤M (divisionWorkspace n) at hback
    omega


/-- Assemble any verified multiplier with exact Newton quotient/remainder. -/
def backend (m : Multiplier) : ArithmeticBackend :=
  ⟨m.run,newtonQuotRem m,m.correct,newton_quot_rem_correct m⟩

private theorem bits_mono : Monotone bits := by
  intro a b hab
  exact bits_le_of_fit (bits_pos b) (hab.trans_lt (fits_bits b))

private theorem workspace_mono : Monotone divisionWorkspace := by
  intro a b hab
  unfold divisionWorkspace reciprocalPrecision
  omega

private theorem glue_mono : Monotone divisionGlue := by
  intro a b hab
  unfold divisionGlue reciprocalPrecision
  omega

private theorem rounds_mono : Monotone divisionRounds := by
  intro a b hab
  exact Nat.add_le_add_right (bits_mono hab) 1

private theorem karatsuba_tariff_mono : Monotone karatsubaTariff := by
  intro a b hab
  unfold karatsubaTariff
  have h := Nat.clog_mono_right 2 hab
  gcongr
  decide

/-- The model has a zero-width tariff of zero. An executed arithmetic
instruction always has a positive operand width. -/
def tariff (wordCost : ℕ) (M : ℕ → ℕ) : Tariff :=
  ⟨wordCost,fun b => if b=0 then 0 else M b,fun b => if b=0 then 0 else quotientTariff M b⟩

theorem backend_realizes (m : Multiplier) (M : ℕ → ℕ) (hm : m.Bounded M)
    (hmono : Monotone M) (wordCost B : ℕ) :
    (backend m).Realizes (tariff wordCost M) B := by
  intro x y
  let b := max (bits x) (bits y)
  have hp : 0<b := (bits_pos x).trans_le (le_max_left _ _)
  have hx : x<2^b := (fits_bits x).trans_le (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hy : y<2^b := (fits_bits y).trans_le (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  change b≤B → (m.run x y).2≤(tariff wordCost M).mulCost b ∧
    (newtonQuotRem m x y).2≤(tariff wordCost M).divCost b
  intro _
  simp only [tariff,if_neg hp.ne']
  exact ⟨hm x y b hx hy,newton_quot_rem_bounded m M hm hmono x y b hx hy hp⟩

private theorem workspace_le_linear (b : ℕ) (hb : 0<b) : divisionWorkspace b≤14*b := by
  unfold divisionWorkspace reciprocalPrecision
  omega

private theorem glue_le_linear (b : ℕ) (hb : 0<b) : divisionGlue b≤1024*b := by
  unfold divisionGlue reciprocalPrecision
  omega

private theorem workspace_log_le (b : ℕ) (hb : 0<b) :
    bits (divisionWorkspace b)≤5*bits b := by
  have hw : divisionWorkspace b<2^(bits b+4) := by
    calc
      _ ≤ 14*b := workspace_le_linear b hb
      _ < 14*2^bits b := Nat.mul_lt_mul_of_pos_left (fits_bits b) (by decide)
      _ ≤ 2^(bits b+4) := by rw [pow_add]; norm_num; omega
  have hh := bits_le_of_fit (by omega) hw
  have hp := bits_pos b
  omega

/-- The fixed-precision reciprocal costs one additional logarithmic factor
when the supplied multiplication has per-bit polylogarithmic cost. -/
def reductionConstant (C degree : ℕ) : ℕ := 4*(28*C*5^degree+1024)

theorem quotient_tariff_polylog (M : ℕ → ℕ) (B C degree b : ℕ)
    (hm : ∀ v≤divisionWorkspace B, 0<v → M v≤C*(bits v)^degree*v)
    (hb : 0<b) (hle : b≤B) :
    quotientTariff M b≤reductionConstant C degree*(bits b)^(degree+1)*b := by
  let w := divisionWorkspace b
  let u := bits b
  have hu : 0<u := bits_pos b
  have hw : 0<w := by unfold w divisionWorkspace; omega
  have hm' := hm w (workspace_mono hle) hw
  have hwidth : w≤14*b := workspace_le_linear b hb
  have hlog : bits w≤5*u := workspace_log_le b hb
  have hm'' : M w≤(14*C*5^degree)*(u^degree*b) := by
    calc
      _ ≤ C*(bits w)^degree*w := hm'
      _ ≤ C*(5*u)^degree*(14*b) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hlog _)) hwidth
      _ = _ := by rw [mul_pow]; ring
  have hbase : b≤u^degree*b := by
    simpa using Nat.mul_le_mul_right b (Nat.one_le_pow _ _ hu)
  have hg := (glue_le_linear b hb).trans (Nat.mul_le_mul_left 1024 hbase)
  have hr : divisionRounds b+2≤4*u := by unfold divisionRounds u at *; omega
  unfold quotientTariff
  calc
    _ ≤ (4*u)*(2*((14*C*5^degree)*(u^degree*b))+1024*(u^degree*b)) :=
      Nat.mul_le_mul hr (Nat.add_le_add (Nat.mul_le_mul_left 2 hm'') hg)
    _ = _ := by unfold reductionConstant; change _=4*(28*C*5^degree+1024)*u^(degree+1)*b; rw [pow_succ]; ring

/-- A multiplication-only polylogarithmic hypothesis provides both
instructions' finite allowance. -/
theorem tariff_polylog_fast_through (M : ℕ → ℕ) (W B C degree : ℕ)
    (hm : ∀ v≤divisionWorkspace B, 0<v → M v≤C*(bits v)^degree*v) :
    (tariff W M).FastThrough B (reductionConstant C degree*(bits B)^(degree+1)) := by
  have hBig : C≤reductionConstant C degree := by
    have hp : 1≤(5:ℕ)^degree := Nat.one_le_pow _ _ (by decide)
    have h := Nat.mul_le_mul_left (28*C) hp
    unfold reductionConstant
    omega
  have hMb (b : ℕ) (hb : b≤B) (hpos : 0<b) :
      M b≤reductionConstant C degree*(bits b)^(degree+1)*b := by
    have hBW : B≤divisionWorkspace B := by unfold divisionWorkspace reciprocalPrecision; omega
    exact (hm b (hb.trans hBW) hpos).trans (Nat.mul_le_mul_right b
      (Nat.mul_le_mul hBig (Nat.pow_le_pow_right (bits_pos b) (Nat.le_succ degree))))
  apply polylog_tariff_fast_through
  · intro b hb
    by_cases hz : b=0
    · simp [tariff,hz]
    · simpa only [tariff,if_neg hz,bits] using hMb b hb (Nat.pos_of_ne_zero hz)
  · intro b hb
    by_cases hz : b=0
    · simp [tariff,hz]
    · simpa only [tariff,if_neg hz,bits] using quotient_tariff_polylog M B C degree b hm
        (Nat.pos_of_ne_zero hz) hb

private theorem pow_clog_le_twice (b : ℕ) (hb : 0<b) : (2:ℕ)^(Nat.clog 2 b)≤2*b := by
  by_cases h : 1<b
  · have h₀ := Nat.pow_pred_clog_lt_self (by decide : 1<(2:ℕ)) h
    change (2:ℕ)^(Nat.clog 2 b-1)<b at h₀
    have h₁ : 0<Nat.clog 2 b := (Nat.lt_clog_iff_pow_lt (by decide : 1<(2:ℕ))).mpr (by simpa using h)
    rw [show Nat.clog 2 b=Nat.clog 2 b-1+1 by omega,pow_succ]
    omega
  · have he : b=1 := by omega
    rw [he]
    decide

private theorem ratio_le (k K : ℕ) (h : k≤K) :
    (3:ℕ)^k≤(3^K/2^K+1)*2^k := by
  have hfactor : (3:ℕ)^k*2^K≤2^k*3^K := by
    let t := K-k
    have hK : k+t=K := Nat.add_sub_of_le h
    calc
      _ = (3:ℕ)^k*(2^k*2^t) := by rw [← pow_add,hK]
      _ ≤ 3^k*(2^k*3^t) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) t))
      _ = 2^k*(3^k*3^t) := by ring
      _ = _ := by rw [← pow_add,hK]
  have hB : 0<(2:ℕ)^K := by positivity
  have hq := (division_interval (3^K) (2^K) hB).2
  have hh : (2:ℕ)^K*3^k≤2^K*((3^K/2^K+1)*2^k) := by
    calc
      _ ≤ (2:ℕ)^k*3^K := by simpa only [mul_comm (2^K) (3^k)] using hfactor
      _ ≤ (2:ℕ)^k*(2^K*(3^K/2^K+1)) := Nat.mul_le_mul_left _ hq.le
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left hh hB

private def karatsubaPerBit (B : ℕ) : ℕ :=
  let K := Nat.clog 2 (divisionWorkspace B)
  288*(3^K/2^K+1)+16

private theorem karatsuba_tariff_linear_through (b B : ℕ) (hb : 0<b)
    (hle : b≤divisionWorkspace B) : karatsubaTariff b≤karatsubaPerBit B*b := by
  let K := Nat.clog 2 (divisionWorkspace B)
  let k := Nat.clog 2 b
  let A := (3:ℕ)^K/2^K+1
  have hk : k≤K := Nat.clog_mono_right 2 hle
  have hs : (3:ℕ)^k≤A*(2*b) :=
    (ratio_le k K hk).trans (Nat.mul_le_mul_left _ (pow_clog_le_twice b hb))
  change 144*3^k+16*b≤(288*A+16)*b
  calc
    _ ≤ 144*(A*(2*b))+16*b := Nat.add_le_add_right (Nat.mul_le_mul_left _ hs) _
    _ = _ := by ring

/-- An explicit finite allowance for the concrete Karatsuba/Newton backend. -/
def concreteAllowance (B : ℕ) : ℕ :=
  (divisionRounds B+2)*(28*karatsubaPerBit B+1024)

theorem concrete_fast_through (wordCost B : ℕ) :
    (tariff wordCost karatsubaTariff).FastThrough B (concreteAllowance B) := by
  intro b hb
  by_cases hz : b=0
  · simp [tariff,hz]
  · have hpos := Nat.pos_of_ne_zero hz
    have hBW : B≤divisionWorkspace B := by unfold divisionWorkspace reciprocalPrecision; omega
    have hm := karatsuba_tariff_linear_through b B hpos (hb.trans hBW)
    have hwork := karatsuba_tariff_linear_through (divisionWorkspace b) B
      (by unfold divisionWorkspace; omega) (workspace_mono hb)
    have hwidth := workspace_le_linear b hpos
    have hglue := glue_le_linear b hpos
    have hrounds := rounds_mono hb
    let A := karatsubaPerBit B
    have ha : A≤concreteAllowance B := by
      have hn : 1≤divisionRounds B+2 := by omega
      exact (by omega : A≤28*A+1024).trans
        (by
          have hh := Nat.mul_le_mul_right (28*A+1024) hn
          rw [Nat.one_mul] at hh
          exact hh)
    simp only [tariff,if_neg hz]
    refine ⟨hm.trans (Nat.mul_le_mul_right b ha),?_⟩
    unfold quotientTariff concreteAllowance
    calc
      _ ≤ (divisionRounds B+2)*(2*(A*(14*b))+1024*b) :=
        Nat.mul_le_mul (by omega) (Nat.add_le_add
          (Nat.mul_le_mul_left 2 (hwork.trans (Nat.mul_le_mul_left A hwidth))) hglue)
      _ = _ := by change _=(divisionRounds B+2)*(28*A+1024)*b; ring

def concreteBackend : ArithmeticBackend := backend karatsubaMultiplier

theorem concrete_backend_realizes (W B : ℕ) :
    concreteBackend.Realizes (tariff W karatsubaTariff) B :=
  backend_realizes karatsubaMultiplier karatsubaTariff karatsuba_bounded karatsuba_tariff_mono W B

/-- The concrete backend discharges the finite tariff premise, with the
allowance determined by operand sizes. -/
theorem run_draft_ram_with_karatsuba (weights : List ℤ) (target : ℤ) (W : ℕ)
    (hW : 1≤W) :
    let B := 2*(draftAccounts weights target).2
    ((runDraftRAM weights target).trace.cost (tariff W karatsubaTariff):ℝ)≤
      (8*(W:ℝ))*solveDraftWork weights target (concreteAllowance B) :=
  run_draft_ram_cost weights target (tariff W karatsubaTariff) _ hW (concrete_fast_through W _)

/-- The RAM theorem with the division assumption removed. A multiplier with
the stated width-sensitive tariff also supplies exact quotient/remainder. -/
theorem run_draft_ram_with_fast_multiplier (weights : List ℤ) (target : ℤ)
    (distinct : Distinct (fun i : Fin weights.length => weights[i]))
    (W : ℕ) (m : Multiplier) (M : ℕ → ℕ) (C degree : ℕ) (hW : 1≤W)
    (hmul : m.Bounded M) (hmono : Monotone M)
    (hm : ∀ v≤divisionWorkspace (2*(draftAccounts weights target).2), 0<v →
      M v≤C*(bits v)^degree*v) :
    let B := 2*(draftAccounts weights target).2
    let a := reductionConstant C degree*(bits B)^(degree+1)
    (backend m).Realizes (tariff W M) B ∧
      ((runDraftRAM weights target).trace.cost (tariff W M):ℝ)≤
      (8*(W:ℝ))*
      ((6144*draftOverheadPolynomial weights.length (primeMagnitudeBits weights) a*
        ((weights.length:ℝ)+1)^2+12*(weights.length:ℝ)+262185)*
          (2:ℝ)^((432838/1000000:ℝ)*weights.length)) :=
  ⟨backend_realizes m M hmul hmono W _,
    run_draft_ram_exponential weights target distinct (tariff W M) _ hW
      (tariff_polylog_fast_through M W _ C degree hm)⟩


end Arithmetic

end DistinctSums.Executable.BitRAM
