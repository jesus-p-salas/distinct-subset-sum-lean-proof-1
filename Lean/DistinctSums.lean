import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite representation and residue filtering for the distinct-sums algorithm. -/

open scoped BigOperators

namespace DistinctSums

noncomputable section

variable {ι A B : Type*} [Fintype ι] [Fintype A] [Fintype B]

def bit : Bool → ℤ
  | false => 0
  | true => 1

@[simp] theorem bit_inj (x y : Bool) : bit x = bit y ↔ x = y := by
  cases x <;> cases y <;> decide

def score (weights coeff : ι → ℤ) : ℤ :=
  ∑ i, weights i * coeff i

def weight (weights : ι → ℤ) (mask : ι → Bool) : ℤ :=
  score weights (bit ∘ mask)

def delta (z x : ι → Bool) : ι → ℤ :=
  fun i => bit (z i) - bit (x i)

omit [Fintype ι] in
theorem delta_value (z x : ι → Bool) (i : ι) :
    delta z x i = -1 ∨ delta z x i = 0 ∨ delta z x i = 1 := by
  unfold delta
  cases z i <;> cases x i <;> decide

omit [Fintype ι] in
@[simp] theorem delta_eq_zero (z x : ι → Bool) (i : ι) :
    delta z x i = 0 ↔ z i = x i := by
  rw [delta, sub_eq_zero, bit_inj]

def changes (z x : ι → Bool) : Finset ι :=
  Finset.univ.filter fun i => z i ≠ x i

def support (d : ι → ℤ) : Finset ι :=
  Finset.univ.filter fun i => d i ≠ 0

@[simp] theorem mem_changes (z x : ι → Bool) (i : ι) :
    i ∈ changes z x ↔ z i ≠ x i := by
  simp [changes]

@[simp] theorem mem_support (d : ι → ℤ) (i : ι) :
    i ∈ support d ↔ d i ≠ 0 := by
  simp [support]

@[simp] theorem support_delta (z x : ι → Bool) : support (delta z x) = changes z x := by
  ext i
  simp

theorem weight_add_score_delta (weights : ι → ℤ) (z x : ι → Bool) :
    weight weights x + score weights (delta z x) = weight weights z := by
  unfold weight score
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply, delta]
  ring

omit [Fintype ι] in
/-- The coordinatewise binary compatibility test recovers the prefix. -/
theorem compatibility_iff (x : ι → Bool) (d : ι → ℤ) :
    (∃ z : ι → Bool, d = delta z x) ↔
    ∀ i, bit (x i) + d i = 0 ∨ bit (x i) + d i = 1 := by
  constructor
  · rintro ⟨z, rfl⟩ i
    unfold delta
    cases z i
    · left
      simp [bit]
    · right
      simp [bit]
  · intro h
    let z : ι → Bool := fun i => decide (bit (x i) + d i = 1)
    refine ⟨z, funext fun i => ?_⟩
    rcases h i with zero | one
    · have hz : z i = false := by simp [z, zero]
      rw [delta, hz, bit]
      omega
    · have hz : z i = true := by simp [z, one]
      rw [delta, hz, bit]
      omega

def leftKey (w : ι → ℤ) (u : A → ℤ) (x : ι → Bool) (a : A → Bool) : ℤ :=
  weight w x + weight u a

def rightKey (w : ι → ℤ) (v : B → ℤ) (d : ι → ℤ) (b : B → Bool) : ℤ :=
  score w d + weight v b

def Covers (w : ι → ℤ) (j p : ℕ) (residues : Finset (ZMod p)) : Prop :=
  ∀ (z : ι → Bool) (shift : ZMod p), ∃ x : ι → Bool,
    (changes z x).card = j ∧ (weight w x : ZMod p) + shift ∈ residues

theorem covers_translate {w : ι → ℤ} {j p : ℕ} {residues : Finset (ZMod p)}
    (h : Covers w j p residues) (r : ZMod p) :
    Covers w j p (residues.image fun x => x + r) := by
  intro z shift
  obtain ⟨x, hx, hr⟩ := h z (shift - r)
  refine ⟨x, hx, Finset.mem_image.mpr ⟨_, hr, ?_⟩⟩
  abel

/-- The congruence filters preserve every exact witness. A compatible exact
join produces a binary witness. This equivalence also establishes NO answers. -/
theorem filtered_join_iff (w : ι → ℤ) (u : A → ℤ) (v : B → ℤ)
    (t : ℤ) (j p : ℕ) (residues : Finset (ZMod p)) (cover : Covers w j p residues) :
    (∃ (x z : ι → Bool) (a : A → Bool) (b : B → Bool) (d : ι → ℤ),
       d = delta z x ∧ (support d).card = j ∧
       leftKey w u x a + rightKey w v d b = t ∧
       (leftKey w u x a : ZMod p) ∈ residues ∧
       (t : ZMod p) - (rightKey w v d b : ZMod p) ∈ residues)
    ↔ ∃ (z : ι → Bool) (a : A → Bool) (b : B → Bool),
       weight w z + weight u a + weight v b = t := by
  constructor
  · rintro ⟨x, z, a, b, d, rfl, _, hkey, _, _⟩
    refine ⟨z, a, b, ?_⟩
    unfold leftKey rightKey at hkey
    linarith [weight_add_score_delta w z x]
  · rintro ⟨z, a, b, hw⟩
    obtain ⟨x, hx, hleft⟩ := cover z (weight u a : ZMod p)
    have hk : leftKey w u x a + rightKey w v (delta z x) b = t := by
      unfold leftKey rightKey
      linarith [weight_add_score_delta w z x]
    have hl : (leftKey w u x a : ZMod p) ∈ residues := by
      simpa [leftKey] using hleft
    have hr : (t : ZMod p) - (rightKey w v (delta z x) b : ZMod p) =
        (leftKey w u x a : ZMod p) := by
      rw [← hk, Int.cast_add, add_sub_cancel_right]
    exact ⟨x, z, a, b, delta z x, rfl, by simpa using hx, hk, hl, hr ▸ hl⟩

def Distinct (w : ι → ℤ) : Prop := Function.Injective (weight w)

theorem leftKey_injective (w : ι → ℤ) (u : A → ℤ) (v : B → ℤ)
    (h : Distinct (Sum.elim (Sum.elim w u) v)) :
    Function.Injective (fun q : (ι → Bool) × (A → Bool) => leftKey w u q.1 q.2) := by
  rintro ⟨x, a⟩ ⟨y, c⟩ heq
  have hjoin : Sum.elim (Sum.elim x a) (fun _ : B => false) =
      Sum.elim (Sum.elim y c) (fun _ : B => false) := by
    apply h
    simpa [weight, score, Fintype.sum_sum_type, leftKey, bit] using heq
  exact Prod.ext
    (funext fun i => congrFun hjoin (.inl (.inl i)))
    (funext fun i => congrFun hjoin (.inl (.inr i)))

def sphere (z : ι → Bool) (j : ℕ) : Finset (ι → Bool) := by
  classical
  exact Finset.univ.filter fun x => (changes z x).card = j

@[simp] theorem mem_sphere (z x : ι → Bool) (j : ℕ) :
    x ∈ sphere z j ↔ (changes z x).card = j := by
  classical
  simp [sphere]

theorem same_bool_of_same_mismatch {a b z : Bool} (h : (z ≠ a) ↔ (z ≠ b)) : a = b := by
  cases z <;> cases a <;> cases b <;> simp_all

theorem changes_injective (z : ι → Bool) : Function.Injective (changes z) := by
  intro x y h
  funext i
  apply same_bool_of_same_mismatch (z := z i)
  simpa using (show i ∈ changes z x ↔ i ∈ changes z y from h ▸ Iff.rfl)

theorem sphere_card (z : ι → Bool) (j : ℕ) :
    (sphere z j).card = (Fintype.card ι).choose j := by
  classical
  rw [← Finset.card_univ, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun x _ => changes z x) ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (mem_sphere z x j).mp hx⟩
  · intro x _ y _ eq
    exact changes_injective z eq
  · intro directions hd
    let x (i : ι) := if i ∈ directions then !(z i) else z i
    have h : changes z x = directions := by
      ext i
      rw [mem_changes]
      by_cases hi : i ∈ directions <;> cases hz : z i <;> simp [x, hi, hz]
    exact ⟨x, (mem_sphere z x j).mpr (h ▸ (Finset.mem_powersetCard.mp hd).2), h⟩

def layerPairs (z : ι → Bool) (j : ℕ) (d : ι → ℤ) :
    Finset ((ι → Bool) × (ι → Bool)) := by
  classical
  exact ((sphere z j) ×ˢ (sphere z j)).filter fun xy => delta xy.1 xy.2 = d

@[simp] theorem mem_layerPairs (z : ι → Bool) (j : ℕ) (d : ι → ℤ)
    (x y : ι → Bool) : (x,y) ∈ layerPairs z j d ↔
      (changes z x).card = j ∧ (changes z y).card = j ∧ delta x y = d := by
  classical
  simp [layerPairs, and_assoc]

theorem off_support_mismatch_eq (z x y : ι → Bool) [DecidableEq ι] :
    changes z x \ changes x y = changes z y \ changes x y := by
  ext i
  simp only [Finset.mem_sdiff, mem_changes]
  cases z i <;> cases x i <;> cases y i <;> decide

theorem on_support_disjoint (z x y : ι → Bool) [DecidableEq ι] :
    Disjoint (changes z x ∩ changes x y) (changes z y ∩ changes x y) := by
  rw [Finset.disjoint_left]
  intro i
  simp only [Finset.mem_inter, mem_changes]
  cases z i <;> cases x i <;> cases y i <;> decide

theorem on_support_union (z x y : ι → Bool) [DecidableEq ι] :
    (changes z x ∩ changes x y) ∪ (changes z y ∩ changes x y) = changes x y := by
  ext i
  simp only [Finset.mem_union, Finset.mem_inter, mem_changes]
  cases z i <;> cases x i <;> cases y i <;> decide

/-- At equal radius a ternary difference has even support, and exactly
half of that support contributes to each mask's distance from the centre. -/
theorem equal_radius_support (z x y : ι → Bool)
    (h : (changes z x).card = (changes z y).card) :
    ∃ r : ℕ, (changes x y).card = 2*r ∧
      (changes z x).card = ((changes z x).card - r) + r ∧
      (by classical exact (changes z x \ changes x y).card) = (changes z x).card - r := by
  classical
  have hx := Finset.card_sdiff_add_card_inter (changes z x) (changes x y)
  have hy := Finset.card_sdiff_add_card_inter (changes z y) (changes x y)
  rw [← off_support_mismatch_eq z x y] at hy
  have hu := Finset.card_union_of_disjoint (on_support_disjoint z x y)
  rw [on_support_union] at hu
  refine ⟨(changes z x ∩ changes x y).card, ?_, ?_, ?_⟩ <;> omega

theorem pair_fixed_by_difference {a b c d : Bool}
    (h : bit a - bit b = bit c - bit d) (hz : bit a - bit b ≠ 0) : a = c ∧ b = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [bit]

/-- The combinatorial collision weight in the draft. Each pair with one
specified difference injects into its common changed coordinates off the support. -/
theorem layer_pairs_le (z : ι → Bool) (j : ℕ) (d : ι → ℤ) :
    (layerPairs z j d).card ≤
      (Fintype.card ι - (support d).card).choose (j - (support d).card / 2) := by
  classical
  let outside := (Finset.univ : Finset ι) \ support d
  let project := fun xy : (ι → Bool) × (ι → Bool) => changes z xy.1 \ support d
  have hc : outside.card = Fintype.card ι - (support d).card := by
    simp [outside, Finset.card_sdiff_of_subset (Finset.subset_univ (support d))]
  rw [← hc, ← Finset.card_powersetCard]
  refine Finset.card_le_card_of_injOn project ?_ ?_
  · rintro ⟨x,y⟩ hxy
    obtain ⟨hx, hy, hd⟩ := (mem_layerPairs z j d x y).mp hxy
    obtain ⟨r, hr, _, hproject⟩ := equal_radius_support z x y (hx.trans hy.symm)
    have hs : support d = changes x y := by rw [← hd, support_delta]
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_, ?_⟩
    · intro i hi
      simp only [project, Finset.mem_sdiff] at hi
      simp [outside, hi.2]
    · simp only [project, hs, hproject, hr, hx]
      congr 1
      omega
  · rintro ⟨x,y⟩ hxy ⟨x',y'⟩ hxy' heq
    have hd := ((mem_layerPairs z j d x y).mp hxy).2.2
    have hd' := ((mem_layerPairs z j d x' y').mp hxy').2.2
    have coordinate (i : ι) : x i = x' i ∧ y i = y' i := by
      have hd1 : bit (x i) - bit (y i) = d i := congrFun hd i
      have hd2 : bit (x' i) - bit (y' i) = d i := congrFun hd' i
      by_cases hi : d i = 0
      · have hmem : i ∉ support d := by simp [hi]
        have eqx : x i = x' i := by
          apply same_bool_of_same_mismatch (z := z i)
          simpa [project, hmem] using (show i ∈ project (x,y) ↔ i ∈ project (x',y') from heq ▸ Iff.rfl)
        have eqy : x i = y i := (delta_eq_zero x y i).mp (hd1.trans hi)
        have eqy' : x' i = y' i := (delta_eq_zero x' y' i).mp (hd2.trans hi)
        exact ⟨eqx, eqy.symm.trans (eqx.trans eqy')⟩
      · exact pair_fixed_by_difference (hd1.trans hd2.symm) (hd1.symm ▸ hi)
    exact Prod.ext (funext fun i => (coordinate i).1) (funext fun i => (coordinate i).2)

def samePairs {X Y : Type*} (s : Finset X) (f : X → Y) : Finset (X × X) := by
  classical
  exact (s ×ˢ s).filter fun xy => f xy.1 = f xy.2

@[simp] theorem mem_samePairs {X Y : Type*} (s : Finset X) (f : X → Y) (x y : X) :
    (x,y) ∈ samePairs s f ↔ x ∈ s ∧ y ∈ s ∧ f x = f y := by
  classical
  simp [samePairs, and_assoc]

def collisions {X Y : Type*} (s : Finset X) (f : X → Y) : Finset (X × X) := by
  classical
  exact (samePairs s f).filter fun xy => xy.1 ≠ xy.2

theorem mem_collisions {X Y : Type*} (s : Finset X) (f : X → Y) (x y : X) :
    (x,y) ∈ collisions s f ↔ x ∈ s ∧ y ∈ s ∧ f x = f y ∧ x ≠ y := by
  classical
  simp [collisions, and_assoc]

theorem samePairs_card {X Y : Type*} (s : Finset X) (f : X → Y) :
    (samePairs s f).card = s.card + (collisions s f).card := by
  classical
  let diag := fun x : X => (x,x)
  have hdiag : (samePairs s f).filter (fun xy => xy.1 = xy.2) = s.image diag := by
    ext ⟨x,y⟩
    simp only [Finset.mem_filter, mem_samePairs, Finset.mem_image, diag, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx, _, _⟩, rfl⟩
      exact ⟨x, hx, rfl, rfl⟩
    · rintro ⟨z, hz, rfl, rfl⟩
      exact ⟨⟨hz, hz, rfl⟩, rfl⟩
  have h := Finset.card_filter_add_card_filter_not (s := samePairs s f)
    (p := fun xy => xy.1 = xy.2)
  rw [hdiag, Finset.card_image_of_injective s (fun _ _ e => congrArg Prod.fst e)] at h
  simpa [collisions] using h.symm

/-- An ordered-collision budget of one per source record preserves at least
half of the source cardinality in the image. -/
theorem image_card_of_collision_bound {X Y : Type*} [DecidableEq Y]
    (s : Finset X) (f : X → Y) (h : (collisions s f).card ≤ s.card) :
    s.card ≤ 2 * (s.image f).card := by
  classical
  let load := fun u => (s.filter fun x => f x = u).card
  have h₁ : ∑ u ∈ s.image f, load u = s.card := (Finset.card_eq_sum_card_image f s).symm
  have h₂ : ∑ u ∈ s.image f, (load u)^2 = (samePairs s f).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun xy : X × X => f xy.1)
      (t := s.image f) (by
        rintro ⟨x,y⟩ hxy
        exact Finset.mem_image_of_mem f ((mem_samePairs s f x y).mp hxy).1)]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    have hf : (samePairs s f).filter (fun xy => f xy.1 = u) =
        (s.filter fun x => f x = u) ×ˢ (s.filter fun x => f x = u) := by
      ext ⟨x,y⟩
      simp only [Finset.mem_filter, mem_samePairs, Finset.mem_product]
      grind
    rw [hf, Finset.card_product, pow_two]
  have h₃ := Finset.sum_mul_sq_le_sq_mul_sq (s.image f) load (fun _ => (1 : ℕ))
  simp only [mul_one, h₁, h₂, one_pow, Finset.sum_const, nsmul_eq_mul] at h₃
  have h₄ : (samePairs s f).card ≤ 2*s.card := by
    rw [samePairs_card]
    omega
  by_cases hs : s.card = 0
  · omega
  apply Nat.le_of_mul_le_mul_left (a := s.card) _ (Nat.pos_of_ne_zero hs)
  calc
    s.card * s.card = s.card ^ 2 := by rw [pow_two]
    _ ≤ (samePairs s f).card * (s.image f).card := by simpa using h₃
    _ ≤ (2*s.card) * (s.image f).card := Nat.mul_le_mul_right _ h₄
    _ = s.card * (2 * (s.image f).card) := by ac_rfl

/-- If the finite set of charged directions contains every modular collision,
the sum of their local combinatorial bounds is a valid collision budget. -/
theorem residue_support_from_direction_budget
    (z : ι → Bool) (j p : ℕ) (w : ι → ℤ) (directions : Finset (ι → ℤ))
    (hdir : ∀ xy ∈ collisions (sphere z j) (fun x => (weight w x : ZMod p)),
      delta xy.1 xy.2 ∈ directions)
    (hcost : ∑ d ∈ directions,
      (Fintype.card ι - (support d).card).choose (j - (support d).card/2) ≤
      (Fintype.card ι).choose j) :
    (Fintype.card ι).choose j ≤
      2 * ((sphere z j).image fun x => (weight w x : ZMod p)).card := by
  classical
  let coll := collisions (sphere z j) (fun x => (weight w x : ZMod p))
  rw [← sphere_card z j]
  apply image_card_of_collision_bound
  calc
    coll.card = ∑ d ∈ directions, (coll.filter fun xy => delta xy.1 xy.2 = d).card :=
      Finset.card_eq_sum_card_fiberwise hdir
    _ ≤ ∑ d ∈ directions, (Fintype.card ι - (support d).card).choose
          (j - (support d).card/2) := by
      apply Finset.sum_le_sum
      intro d _
      refine (Finset.card_le_card ?_).trans (layer_pairs_le z j d)
      rintro ⟨x,y⟩ h
      simp only [coll, collisions, Finset.mem_filter, mem_samePairs, mem_sphere] at h
      exact (mem_layerPairs z j d x y).mpr ⟨h.1.1.1, h.1.1.2.1, h.2⟩
    _ ≤ (sphere z j).card := by simpa [sphere_card] using hcost

/-- The arithmetic link between equal modular keys and nonzero exact
ternary differences, using injectivity only on the binary mask map. -/
theorem collision_gives_divisor (w : ι → ℤ) (p : ℕ) (x y : ι → Bool)
    (distinct : Distinct w) (hxy : x ≠ y)
    (hm : (weight w x : ZMod p) = (weight w y : ZMod p)) :
    score w (delta x y) ≠ 0 ∧ (p : ℤ) ∣ score w (delta x y) := by
  have difference : score w (delta x y) = weight w x - weight w y := by
    linarith [weight_add_score_delta w x y]
  rw [difference]
  refine ⟨sub_ne_zero.mpr (fun eq => hxy (distinct eq)), ?_⟩
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub (weight w y) (weight w x) p).mp hm.symm

def ternaryLayerDirections (j : ℕ) : Finset (ι → ℤ) := by
  classical
  let masks := (Finset.univ : Finset (ι → Bool))
  exact ((masks ×ˢ masks).image fun xy => delta xy.1 xy.2).filter
    fun d => d ≠ 0 ∧ Even (support d).card ∧ (support d).card ≤ 2*j

def directionCharge (j : ℕ) (d : ι → ℤ) : ℕ :=
  (Fintype.card ι - (support d).card).choose (j-(support d).card/2)

def primeScore (w : ι → ℤ) (j p : ℕ) : ℕ :=
  ∑ d ∈ ternaryLayerDirections j, directionCharge j d * (score w d).natAbs.factorization p

/-- A child remainder can be obtained from its parent remainder. -/
theorem remainder_tree_step (x parent child : ℕ) (h : child ∣ parent) :
    (x % parent) % child = x % child := Nat.mod_mod_of_dvd x h

/-- With a nonzero remainder at a power of p, valuation extraction only
needs the bounded remainder. -/
theorem nonzero_remainder_valuation {p e x : ℕ} (hp : p.Prime) (hx : x ≠ 0)
    (hr : x % p^e ≠ 0) :
    (x % p^e).factorization p = x.factorization p := by
  have a : x.factorization p < e := by
    by_contra! h
    exact hr (Nat.mod_eq_zero_of_dvd ((hp.pow_dvd_iff_le_factorization hx).mpr h))
  have b : (x % p^e).factorization p < e := by
    by_contra! h
    have hd := (hp.pow_dvd_iff_le_factorization hr).mpr h
    exact (not_le_of_gt (Nat.mod_lt _ (Nat.pow_pos hp.pos)))
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hr) hd)
  have preserves (k : ℕ) (hk : k ≤ e) : p^k ∣ x % p^e ↔ p^k ∣ x := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
      Nat.mod_mod_of_dvd x (pow_dvd_pow p hk)]
  apply le_antisymm
  · apply (hp.pow_dvd_iff_le_factorization hx).mp
    exact (preserves _ b.le).mp ((hp.pow_dvd_iff_le_factorization hr).mpr le_rfl)
  · apply (hp.pow_dvd_iff_le_factorization hr).mp
    exact (preserves _ a.le).mpr ((hp.pow_dvd_iff_le_factorization hx).mpr le_rfl)

/-- At the chosen modulus precision a zero remainder rejects the prime. -/
theorem zero_remainder_exceeds_cap {p x : ℕ} (hp : p.Prime) (hx : x ≠ 0)
    (cap weight : ℕ) (hw : 0 < weight) (hz : x % p^(cap/weight+1) = 0) :
    cap < weight*x.factorization p := by
  have hval := (hp.pow_dvd_iff_le_factorization hx).mp (Nat.dvd_of_mod_eq_zero hz)
  have hquot := Nat.mod_add_div cap weight
  have hmod := Nat.mod_lt cap hw
  have hcap : cap < weight*(cap/weight+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  exact hcap.trans_le (Nat.mul_le_mul_left weight hval)

/-- A prime passing the draft's weighted valuation test preserves at least
half of the records in every sphere, in distinct residue classes. -/
theorem certified_prime_support (w : ι → ℤ) (j p : ℕ) (hp : p.Prime)
    (distinct : Distinct w) (hscore : primeScore w j p ≤ (Fintype.card ι).choose j)
    (z : ι → Bool) :
    (Fintype.card ι).choose j ≤
      2 * ((sphere z j).image fun x => (weight w x : ZMod p)).card := by
  classical
  let selected := (ternaryLayerDirections j).filter fun d => (p : ℤ) ∣ score w d
  apply residue_support_from_direction_budget z j p w selected
  · rintro ⟨x,y⟩ hxy
    obtain ⟨hsx, hsy, hm, hne⟩ := (mem_collisions (sphere z j) _ x y).mp hxy
    obtain ⟨hnonzero, hdvd⟩ := collision_gives_divisor w p x y distinct hne hm
    have hx := (mem_sphere z x j).mp hsx
    have hy := (mem_sphere z y j).mp hsy
    obtain ⟨r, hr, hsum, _⟩ := equal_radius_support z x y (hx.trans hy.symm)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(x,y), by simp, rfl⟩, ?_⟩, hdvd⟩
    refine ⟨?_, ?_, ?_⟩
    · intro eq
      apply hnonzero
      simp [eq, score]
    · rw [support_delta, hr]
      exact ⟨r, by omega⟩
    · rw [support_delta, hr]
      omega
  · change (∑ d ∈ selected, directionCharge j d) ≤ _
    calc
      _ ≤ ∑ d ∈ selected, directionCharge j d * (score w d).natAbs.factorization p := by
        refine Finset.sum_le_sum (fun d hd => ?_)
        have hn : score w d ≠ 0 := by
          have he := (Finset.mem_filter.mp hd).1
          obtain ⟨⟨x,y⟩, _, hxy⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he).1
          intro hz
          have hx : weight w x = weight w y := by
            have h := weight_add_score_delta w x y
            rw [hxy, hz, add_zero] at h
            exact h.symm
          have eq := distinct hx
          have hd₀ : d = 0 := by
            rw [← hxy, eq]
            funext i
            simp [delta]
          exact (Finset.mem_filter.mp he).2.1 hd₀
        have hdiv : p ∣ (score w d).natAbs :=
          Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (Finset.mem_filter.mp hd).2)
        have hv := hp.factorization_pos_of_dvd (by simpa using hn) hdiv
        exact (mul_one _).symm.le.trans (Nat.mul_le_mul_left _ hv)
      _ ≤ primeScore w j p := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ _ := hscore

/-- The pool argument, conditional on the total valuation mass per
difference and the size of the prime pool. -/
theorem exists_score_le {P D : Type*} (pool : Finset P) (directions : Finset D)
    (charge : D → ℕ) (valuation : P → D → ℕ) (mass cap : ℕ)
    (hpool : pool.Nonempty)
    (hvals : ∀ d ∈ directions, ∑ p ∈ pool, valuation p d ≤ mass)
    (hbudget : (∑ d ∈ directions, charge d) * mass ≤ pool.card * cap) :
    ∃ p ∈ pool, ∑ d ∈ directions, charge d * valuation p d ≤ cap := by
  let score : P → ℕ := fun p => ∑ d ∈ directions, charge d * valuation p d
  have havg : ∑ p ∈ pool, score p ≤ pool.card * cap := by
    calc
      ∑ p ∈ pool, score p = ∑ d ∈ directions, charge d * ∑ p ∈ pool, valuation p d := by
        simp only [score, Finset.mul_sum]
        rw [Finset.sum_comm]
      _ ≤ ∑ d ∈ directions, charge d * mass :=
        Finset.sum_le_sum fun d hd => Nat.mul_le_mul_left _ (hvals d hd)
      _ ≤ pool.card * cap := by simpa only [Finset.sum_mul] using hbudget
  by_contra! none_passes
  have too_large : ∑ p ∈ pool, (cap+1) ≤ ∑ p ∈ pool, score p :=
    Finset.sum_le_sum fun p hp => Nat.succ_le_of_lt (none_passes p hp)
  have hlower : pool.card * (cap+1) ≤ ∑ p ∈ pool, score p := by
    simpa using too_large
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left (by omega) hpool.card_pos))
    (hlower.trans havg)

/-- One difference has a bounded total valuation across a finite prime
pool. The bound is stated as a power to avoid rounding logarithms. -/
theorem pool_valuation_bound (pool : Finset ℕ) (q x mass : ℕ)
    (hq : 2 ≤ q) (hx : x ≠ 0) (hpool : ∀ p ∈ pool, q ≤ p) (hsize : x < q^(mass+1)) :
    ∑ p ∈ pool, x.factorization p ≤ mass := by
  have prod_bound : q^(∑ p ∈ pool, x.factorization p) ≤ x := by
    rw [← Finset.prod_pow_eq_pow_sum]
    calc
      _ ≤ ∏ p ∈ pool, p^x.factorization p :=
        Finset.prod_le_prod' fun p hp => Nat.pow_le_pow_left (hpool p hp) _
      _ ≤ ∏ p ∈ pool ∪ x.primeFactors, p^x.factorization p := by
        apply Finset.prod_le_prod_of_subset_of_one_le' Finset.subset_union_left
        intro p hp _
        rcases Finset.mem_union.mp hp with a | a
        · exact Nat.one_le_pow _ _ (by have := hpool p a; omega)
        · exact Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors a).pos
      _ = ∏ p ∈ x.primeFactors, p^x.factorization p := by
        symm
        apply Finset.prod_subset Finset.subset_union_right
        intro p _ hnot
        have hz : x.factorization p = 0 := by
          exact Finsupp.notMem_support_iff.mp hnot
        rw [hz, pow_zero]
      _ = x := by
        rw [← Nat.prod_factorization_eq_prod_primeFactors, Nat.factorization_prod_pow_eq_self hx]
  by_contra! too_large
  have h := Nat.pow_le_pow_right (by omega : 0 < q) (Nat.succ_le_of_lt too_large)
  exact (not_le_of_gt hsize) (h.trans prod_bound)

/-- The finite prime-pool guarantee. The analytic step in the draft
supplies a pool with enough primes and the needed magnitude budget. -/
theorem prime_pool_preserves_spheres (w : ι → ℤ) (j q mass : ℕ) (pool : Finset ℕ)
    (distinct : Distinct w) (hq : 2 ≤ q) (hpool : pool.Nonempty)
    (hprime : ∀ p ∈ pool, p.Prime ∧ q ≤ p)
    (hmagnitude : ∀ d ∈ ternaryLayerDirections j, (score w d).natAbs < q^(mass+1))
    (hbudget : (∑ d ∈ ternaryLayerDirections j, directionCharge j (d : ι → ℤ)) * mass ≤
      pool.card * (Fintype.card ι).choose j) :
    ∃ p ∈ pool, p.Prime ∧ ∀ z : ι → Bool,
      (Fintype.card ι).choose j ≤
        2 * ((sphere z j).image fun x => (weight w x : ZMod p)).card := by
  have hvals (d : ι → ℤ) (hd : d ∈ ternaryLayerDirections j) :
      ∑ p ∈ pool, (score w d).natAbs.factorization p ≤ mass := by
    by_cases hzero : (score w d).natAbs = 0
    · simp [hzero]
    · exact pool_valuation_bound pool q _ mass hq hzero
        (fun p hp => (hprime p hp).2) (hmagnitude d hd)
  obtain ⟨p, hp, hscore⟩ := exists_score_le pool (ternaryLayerDirections j) (directionCharge j)
    (fun p (d : ι → ℤ) => (score w d).natAbs.factorization p) mass _
    hpool hvals hbudget
  exact ⟨p, hp, (hprime p hp).1, certified_prime_support w j p (hprime p hp).1 distinct hscore⟩

theorem weighted_binomial_identity (m j r : ℕ) (hr : r ≤ j) :
    m.choose (2*r) * (2*r).choose r * (m-2*r).choose (j-r) =
      m.choose j * j.choose r * (m-j).choose r := by
  have h₁ := Nat.choose_mul (n := m) (k := 2*r) (s := r) (by omega)
  have h₂ := Nat.choose_mul (n := m) (k := j) (s := r) hr
  have h₃ := Nat.choose_mul (n := m-r) (k := j) (s := r) hr
  have h₄ := Nat.choose_mul (n := m-r) (k := j) (s := j-r) (by omega)
  rw [Nat.choose_symm hr] at h₄
  rw [show 2*r-r=r by omega] at h₁
  rw [show j-(j-r)=r by omega, show m-r-(j-r)=m-j by omega] at h₄
  rw [h₁, h₂, mul_assoc, mul_assoc, show m-2*r=m-r-r by omega, ← h₃, ← h₄]

/-- Exact combinatorial upper bound for the total weight of ternary
differences before restricting to differences divisible by a prime. -/
theorem total_difference_weight (m j : ℕ) (hj : 2*j ≤ m) :
    (∑ r ∈ Finset.range (j+1),
      m.choose (2*r) * 2^(2*r) * (m-2*r).choose (j-r))
      ≤ (m+1) * (m.choose j)^2 := by
  have hV : (∑ r ∈ Finset.range (j+1), j.choose r * (m-j).choose r) = m.choose j := by
    have hv := Nat.add_choose_eq (m-j) j j
    rw [show m-j+j=m by omega, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hv
    rw [hv]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    have h : r ≤ j := by simpa using hr
    rw [Nat.choose_symm h, Nat.mul_comm]
  calc
    _ ≤ ∑ r ∈ Finset.range (j+1), (m+1) * m.choose j * (j.choose r * (m-j).choose r) := by
      apply Finset.sum_le_sum
      intro r hr
      have h : r ≤ j := by simpa using hr
      have central : 2^(2*r) ≤ (m+1)*(2*r).choose r := by
        rw [← Nat.sum_range_choose]
        calc
          _ ≤ ∑ _ ∈ Finset.range (2*r+1), (2*r).choose r := by
            apply Finset.sum_le_sum
            intro i _
            simpa only [show 2*r/2=r by omega] using Nat.choose_le_middle i (2*r)
          _ = (2*r+1)*(2*r).choose r := by simp
          _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
      calc
        _ ≤ m.choose (2*r) * ((m+1)*(2*r).choose r) * (m-2*r).choose (j-r) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ central)
        _ = (m+1) * (m.choose (2*r) * (2*r).choose r * (m-2*r).choose (j-r)) := by ac_rfl
        _ = _ := by rw [weighted_binomial_identity m j r h]; ac_rfl
    _ = _ := by rw [← Finset.mul_sum, hV, pow_two, mul_assoc]

theorem ternary_direction_facts {j : ℕ} {d : ι → ℤ} (h : d ∈ ternaryLayerDirections j) :
    (∀ i, d i = -1 ∨ d i = 0 ∨ d i = 1) ∧
      Even (support d).card ∧ (support d).card ≤ 2*j := by
  classical
  simp only [ternaryLayerDirections, Finset.mem_filter, Finset.mem_image,
    Finset.mem_product, Finset.mem_univ, and_self, true_and] at h
  obtain ⟨⟨⟨x,y⟩, rfl⟩, _, even, size⟩ := h
  exact ⟨delta_value x y, even, size⟩

theorem fixed_support_directions_le (j : ℕ) (S : Finset ι) :
    (by classical exact
      ((ternaryLayerDirections j).filter fun d : ι → ℤ => support d = S).card) ≤ 2^S.card := by
  classical
  let positive (d : ι → ℤ) := S.filter fun i => d i = 1
  rw [← Finset.card_powerset]
  refine Finset.card_le_card_of_injOn positive ?_ ?_
  · intro d _
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  · intro a ha b hb eq
    have ainfo := Finset.mem_filter.mp ha
    have binfo := Finset.mem_filter.mp hb
    funext i
    have av := (ternary_direction_facts ainfo.1).1 i
    have bv := (ternary_direction_facts binfo.1).1 i
    have asupp : i ∈ S ↔ a i ≠ 0 := by rw [← ainfo.2, mem_support]
    have bsupp : i ∈ S ↔ b i ≠ 0 := by rw [← binfo.2, mem_support]
    have same : i ∈ positive a ↔ i ∈ positive b := by rw [eq]
    simp only [positive, Finset.mem_filter] at same
    by_cases inside : i ∈ S
    · simp only [inside, true_and] at same
      have a0 := asupp.mp inside
      have b0 := bsupp.mp inside
      omega
    · have a0 : a i = 0 := by by_contra h; exact inside (asupp.mpr h)
      have b0 : b i = 0 := by by_contra h; exact inside (bsupp.mpr h)
      rw [a0,b0]

theorem fixed_size_directions_le (j u : ℕ) :
    (by classical exact
      ((ternaryLayerDirections j).filter fun d : ι → ℤ => (support d).card = u).card) ≤
      (Fintype.card ι).choose u * 2^u := by
  classical
  let level := (ternaryLayerDirections j).filter fun d : ι → ℤ => (support d).card = u
  let supports := (Finset.univ : Finset ι).powersetCard u
  change level.card ≤ _
  have maps : ∀ d ∈ level, support d ∈ supports := by
    intro d hd
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hd).2⟩
  rw [Finset.card_eq_sum_card_fiberwise maps]
  calc
    _ ≤ ∑ _ ∈ supports, 2^u := by
      refine Finset.sum_le_sum fun S hS => ?_
      have hcard := (Finset.mem_powersetCard.mp hS).2
      rw [← hcard]
      refine (Finset.card_le_card ?_).trans (fixed_support_directions_le j S)
      intro d hd
      have ⟨hd', hsup⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd').1, hsup⟩
    _ = _ := by simp [supports, Finset.card_powersetCard]

/-- Connect the actual finite ternary direction set in the prime test to the
binomial sum that bounds the total weight in the paper. -/
theorem actual_direction_budget (j : ℕ) (h : 2*j ≤ Fintype.card ι) :
    (∑ d ∈ ternaryLayerDirections j, directionCharge j (d : ι → ℤ)) ≤
      (Fintype.card ι+1) * ((Fintype.card ι).choose j)^2 := by
  classical
  let m := Fintype.card ι
  let half (d : ι → ℤ) := (support d).card/2
  let coeff (r : ℕ) := (m-2*r).choose (j-r)
  have even_twice {d : ι → ℤ} (hd : d ∈ ternaryLayerDirections j) :
      (support d).card = 2*half d := by
    obtain ⟨a, ha⟩ := (ternary_direction_facts hd).2.1
    unfold half
    omega
  have maps : ∀ d ∈ ternaryLayerDirections j, half d ∈ Finset.range (j+1) := by
    intro d hd
    rw [Finset.mem_range]
    have hsize := (ternary_direction_facts hd).2.2
    have htwice := even_twice hd
    omega
  calc
    _ = ∑ d ∈ ternaryLayerDirections j, coeff (half d) := by
      apply Finset.sum_congr rfl
      intro d hd
      unfold directionCharge coeff m half
      rw [← show (support d).card = 2 * ((support d).card / 2) from even_twice hd]
    _ = ∑ r ∈ Finset.range (j+1), ∑ d ∈ (ternaryLayerDirections j).filter (fun d => half d = r),
          coeff r := (Finset.sum_fiberwise_of_maps_to' maps coeff).symm
    _ ≤ ∑ r ∈ Finset.range (j+1), m.choose (2*r) * 2^(2*r) * coeff r := by
      apply Finset.sum_le_sum
      intro r _
      simp only [Finset.sum_const, nsmul_eq_mul]
      apply Nat.mul_le_mul_right
      refine (Finset.card_le_card ?_).trans (fixed_size_directions_le j (2*r))
      intro d hd
      have ⟨hd', hr⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨hd', (even_twice hd').trans (congrArg (2*·) hr)⟩
    _ ≤ _ := total_difference_weight m j h

def primesAtMost (x : ℕ) : Finset ℕ :=
  (Finset.range (x+1)).filter Nat.Prime

def primeWindow (a : ℕ) : Finset ℕ :=
  (primesAtMost (2^a)).filter fun p => 2^((a+1)/2) ≤ p

private theorem choose_le_prime_power_count (x k : ℕ) (hx : 0 < x) (hk : k ≤ x) :
    x.choose k ≤ x^((primesAtMost x).card) := by
  classical
  have core : ∏ p ∈ primesAtMost x, p^(x.choose k).factorization p = x.choose k := by
    conv_rhs => rw [← Nat.prod_pow_factorization_choose x k hk]
    apply Finset.prod_subset (Finset.filter_subset _ _)
    intro p hp absent
    have hnp : ¬ p.Prime := fun h => absent (Finset.mem_filter.mpr ⟨hp,h⟩)
    rw [Nat.factorization_eq_zero_of_not_prime _ hnp, pow_zero]
  rw [← core, ← Finset.prod_const]
  exact Finset.prod_le_prod' fun p _ => Nat.pow_factorization_choose_le hx

private theorem half_power_ge_double (a : ℕ) (ha : 12 ≤ a) : 2*a ≤ 2^(a/2) := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases hsmall : a ≤ 13
    · interval_cases a <;> decide
    · have back := ih (a-2) (by omega) (by omega)
      rw [show a/2 = (a-2)/2+1 by omega, pow_succ]
      exact (show 2*a ≤ (2*(a-2))*2 by omega).trans (Nat.mul_le_mul_right _ back)

/-- Elementary prime availability in the power-of-two window used in the draft. -/
theorem prime_window_card (a : ℕ) (ha : 12 ≤ a) :
    2^a ≤ 4*(a*(primeWindow a).card) := by
  classical
  let X : ℕ := 2^a
  let Q : ℕ := 2^((a+1)/2)
  let all := primesAtMost X
  let small := all.filter fun p => ¬ Q ≤ p
  have hX : 0 < X := Nat.pow_pos (by decide)
  have width : 2*(X/2) = X := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
    dsimp [X]
    rw [pow_succ]
    omega
  have central : 2^X ≤ (X+1)*X^all.card := by
    have hlo := Nat.four_pow_le_two_mul_add_one_mul_central_binom (X/2)
    rw [show (4:ℕ) = 2^2 by decide, ← pow_mul, width] at hlo
    exact hlo.trans (Nat.mul_le_mul_left _ (choose_le_prime_power_count X (X/2) hX (by omega)))
  have hcount : X ≤ a*(all.card) + (a+1) := by
    have hexp : 2^X ≤ 2^(a*all.card+(a+1)) := by
      rw [pow_add, pow_mul, pow_succ, ← show (2:ℕ)^a = X from rfl]
      exact central.trans (by
        rw [mul_comm (X^all.card), show X*2=2*X by omega]
        exact Nat.mul_le_mul_right _ (by omega))
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp hexp
  have hsmall : small.card ≤ Q := by
    rw [← Finset.card_range Q]
    apply Finset.card_le_card
    intro p hp
    exact Finset.mem_range.mpr (lt_of_not_ge (Finset.mem_filter.mp hp).2)
  have hparts : all.card = (primeWindow a).card + small.card := by
    symm
    exact Finset.card_filter_add_card_filter_not (fun p => Q ≤ p)
  have hsplit : a*all.card = a*(primeWindow a).card + a*small.card := by
    rw [hparts, Nat.mul_add]
  have hsub := Nat.mul_le_mul_left a hsmall
  have hhalf := half_power_ge_double a ha
  have hxq : 2*(a*Q) ≤ X := by
    calc
      _ = (2*a)*Q := by ac_rfl
      _ ≤ 2^(a/2)*Q := Nat.mul_le_mul_right _ hhalf
      _ = X := by
        unfold Q X
        rw [← pow_add, show a/2+(a+1)/2=a by omega]
  have hquarter : 4*(a+1) ≤ X := by
    have hq : 4 ≤ Q := by
      change (2:ℕ)^2 ≤ 2^((a+1)/2)
      exact Nat.pow_le_pow_right (by decide) (by omega)
    calc
      _ ≤ (2*a)*4 := by omega
      _ ≤ (2*a)*Q := Nat.mul_le_mul_left _ hq
      _ = 2*(a*Q) := by ac_rfl
      _ ≤ X := hxq
  change X ≤ _
  omega

/-- The explicit prime window in the draft contains a passing prime. -/
theorem passing_prime_in_window (w : ι → ℤ) (j β a : ℕ)
    (hj : 2*j ≤ Fintype.card ι) (ha : 12 ≤ a)
    (hmagnitude : ∀ d ∈ ternaryLayerDirections j, (score w d).natAbs < 2^β)
    (hsize : 8*(Fintype.card ι+1)*β*(Fintype.card ι).choose j ≤ 2^a) :
    ∃ p ∈ primeWindow a, p.Prime ∧ primeScore w j p ≤ (Fintype.card ι).choose j := by
  classical
  let m := Fintype.card ι
  let K := m.choose j
  let v := (a+1)/2
  let q : ℕ := 2^v
  let mass := β/v
  let pool := primeWindow a
  have hv : 0 < v := by dsimp [v]; omega
  have hq : 2 ≤ q := by
    change (2:ℕ)^1 ≤ 2^v
    exact Nat.pow_le_pow_right (by decide) hv
  have hwindow : 2^a ≤ 4*(a*pool.card) := prime_window_card a ha
  have hnonempty : pool.Nonempty := by
    apply Finset.card_pos.mp
    by_contra! hzero
    have hx : 0 < (2:ℕ)^a := Nat.pow_pos (by decide)
    have hz : pool.card = 0 := by omega
    rw [hz, Nat.mul_zero, Nat.mul_zero] at hwindow
    omega
  have hpool (p : ℕ) (hp : p ∈ pool) : p.Prime ∧ q ≤ p :=
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2, (Finset.mem_filter.mp hp).2⟩
  have hprod : v*mass ≤ β := by
    rw [mul_comm]
    exact Nat.div_mul_le_self β v
  have hbits : β ≤ v*(mass+1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have hremainder := Nat.mod_lt β hv
    have heq := Nat.mod_add_div β v
    change β % v + v*mass = β at heq
    omega
  have hval (d : ι → ℤ) (hd : d ∈ ternaryLayerDirections j) :
      ∑ p ∈ pool, (score w d).natAbs.factorization p ≤ mass := by
    by_cases hz : (score w d).natAbs = 0
    · simp [hz]
    apply pool_valuation_bound pool q _ mass hq hz (fun p hp => (hpool p hp).2)
    unfold q
    rw [← pow_mul]
    exact (hmagnitude d hd).trans_le (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hbits)
  have ham : a*mass ≤ 2*β := by
    have h₁ : a ≤ 2*v := by dsimp [v]; omega
    calc
      _ ≤ (2*v)*mass := Nat.mul_le_mul_right _ h₁
      _ = 2*(v*mass) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ hprod
  have hcard : (m+1)*K*mass ≤ pool.card := by
    apply Nat.le_of_mul_le_mul_left (c := 4*a) _ (by omega)
    calc
      _ = 4*(m+1)*K*(a*mass) := by ac_rfl
      _ ≤ 4*(m+1)*K*(2*β) := Nat.mul_le_mul_left _ ham
      _ = 8*(m+1)*β*K := by
        have hh : (4:ℕ)*2 = 8 := by decide
        rw [← hh]
        ac_rfl
      _ ≤ 2^a := hsize
      _ ≤ _ := by simpa [mul_assoc] using hwindow
  have hbudget :
      (∑ d ∈ ternaryLayerDirections j, directionCharge j (d : ι → ℤ))*mass ≤ pool.card*K := by
    calc
      _ ≤ ((m+1)*K^2)*mass := Nat.mul_le_mul_right _ (actual_direction_budget j hj)
      _ = ((m+1)*K*mass)*K := by rw [pow_two]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ hcard
  obtain ⟨p, hp, hscore⟩ := exists_score_le pool (ternaryLayerDirections j) (directionCharge j)
    (fun p (d : ι → ℤ) => (score w d).natAbs.factorization p) mass K hnonempty hval hbudget
  exact ⟨p, hp, (hpool p hp).1, hscore⟩

/-- Select a concrete polynomial-sized search window from the layer size
and the bit bound on the weighted differences. -/
theorem bounded_prime_certificate (w : ι → ℤ) (j β : ℕ)
    (hj : 2*j ≤ Fintype.card ι)
    (hmagnitude : ∀ d ∈ ternaryLayerDirections j, (score w d).natAbs < 2^β) :
    ∃ p < 2 * max 4096 (8*(Fintype.card ι+1)*β*(Fintype.card ι).choose j),
      p.Prime ∧ primeScore w j p ≤ (Fintype.card ι).choose j := by
  let threshold := 8*(Fintype.card ι+1)*β*(Fintype.card ι).choose j
  let x := max 4096 threshold
  let a := Nat.clog 2 x
  have ha : 12 ≤ a := by
    have hx : (2:ℕ)^12 ≤ x := le_max_left _ _
    simpa [Nat.clog_pow _ _ (by decide : 1 < 2), a] using Nat.clog_mono_right 2 hx
  have hlo : x ≤ 2^a := Nat.le_pow_clog (by decide) _
  have hpred : (2:ℕ)^a.pred < x := Nat.pow_pred_clog_lt_self (by decide)
    (lt_of_lt_of_le (by decide : 1 < 4096) (le_max_left _ _))
  have ha_pos : 0 < a := (by decide : 0 < 12).trans_le ha
  have hsucc : a.pred+1 = a := Nat.succ_pred_eq_of_pos ha_pos
  have hhi : (2:ℕ)^a < 2*x := by
    calc
      _ = (2:ℕ)^a.pred * 2 := (congrArg (fun k => (2:ℕ)^k) hsucc.symm).trans (pow_succ _ _)
      _ < x*2 := Nat.mul_lt_mul_of_pos_right hpred (by decide)
      _ = _ := by ac_rfl
  obtain ⟨p, hp, prime, pass⟩ := passing_prime_in_window w j β a hj ha hmagnitude
    ((le_max_right _ _).trans hlo)
  have hp' : p ≤ 2^a := by
    have hin := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    rw [Finset.mem_range] at hin
    omega
  exact ⟨p,hp'.trans_lt hhi,prime,pass⟩

/-- Some residue hits at least the average number of pending translated
supports. The hypotheses are stated directly on the finite incidence table. -/
theorem exists_cover_step {X G : Type*} (pending : Finset X) (classes : Finset G)
    (support : X → Finset G) (d : ℕ) (hclasses : classes.Nonempty)
    (hsub : ∀ x ∈ pending, support x ⊆ classes)
    (hsize : ∀ x ∈ pending, d ≤ (support x).card) :
    ∃ r ∈ classes, pending.card * d ≤
      classes.card * (by classical exact (pending.filter fun x => r ∈ support x).card) := by
  classical
  let gain := fun r => (pending.filter fun x => r ∈ support x).card
  have double_count : ∑ r ∈ classes, gain r = ∑ x ∈ pending, (support x).card := by
    calc
      _ = ∑ r ∈ classes, ∑ x ∈ pending, if r ∈ support x then (1 : ℕ) else 0 := by
        refine Finset.sum_congr rfl ?_
        intro r _
        simp only [gain]
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      _ = ∑ x ∈ pending, ∑ r ∈ classes, if r ∈ support x then (1 : ℕ) else 0 :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [← Finset.sum_filter]
        have hf : (classes.filter fun r => r ∈ support x) = support x := by
          ext r
          exact ⟨fun hr => (Finset.mem_filter.mp hr).2,
            fun hr => Finset.mem_filter.mpr ⟨hsub x hx hr, hr⟩⟩
        rw [hf, Finset.card_eq_sum_ones]
  obtain ⟨r, hr, hrmax⟩ := Finset.exists_max_image classes gain hclasses
  refine ⟨r, hr, ?_⟩
  change pending.card * d ≤ classes.card * gain r
  calc
    pending.card * d = ∑ _ ∈ pending, d := by simp
    _ ≤ ∑ x ∈ pending, (support x).card := Finset.sum_le_sum hsize
    _ = ∑ y ∈ classes, gain y := double_count.symm
    _ ≤ ∑ _ ∈ classes, gain r := Finset.sum_le_sum hrmax
    _ = _ := by simp

def remainingRows {X G : Type*} (rows : Finset X) (supports : X → Finset G)
    (selected : Finset G) : Finset X := by
  classical
  exact rows.filter fun x => ∀ r ∈ selected, r ∉ supports x

theorem mem_remainingRows {X G : Type*} (rows : Finset X) (supports : X → Finset G)
    (selected : Finset G) (x : X) :
    x ∈ remainingRows rows supports selected ↔ x ∈ rows ∧ ∀ r ∈ selected, r ∉ supports x := by
  classical
  simp [remainingRows]

/-- After k selections the number of pending rows is at most the original
number multiplied by (1-d/p)^k, written without division. -/
theorem greedy_cover_bound {X G : Type*} (rows : Finset X) (classes : Finset G)
    (supports : X → Finset G) (d : ℕ) (hclasses : classes.Nonempty) (hd : d ≤ classes.card)
    (hsub : ∀ x ∈ rows, supports x ⊆ classes)
    (hsize : ∀ x ∈ rows, d ≤ (supports x).card) (k : ℕ) :
    ∃ chosen : Finset G, chosen ⊆ classes ∧ chosen.card ≤ k ∧
      (remainingRows rows supports chosen).card * classes.card^k ≤
        rows.card * (classes.card-d)^k := by
  classical
  induction k with
  | zero => exact ⟨∅, Finset.empty_subset _, by simp, by simp [remainingRows]⟩
  | succ k ih =>
    obtain ⟨chosen, hchosen, hcard, hbound⟩ := ih
    let pending := remainingRows rows supports chosen
    have hrow : pending ⊆ rows := fun _ hx => (mem_remainingRows _ _ _ _).mp hx |>.1
    obtain ⟨r, hr, hgain⟩ := exists_cover_step pending classes supports d hclasses
      (fun x hx => hsub x (hrow hx)) (fun x hx => hsize x (hrow hx))
    let hit := pending.filter fun x => r ∈ supports x
    let next := remainingRows rows supports (insert r chosen)
    have hnext : next = pending.filter fun x => r ∉ supports x := by
      ext x
      simp only [next, pending, mem_remainingRows, Finset.forall_mem_insert, Finset.mem_filter]
      tauto
    have hpart : hit.card + next.card = pending.card := by
      rw [hnext]
      exact Finset.card_filter_add_card_filter_not (fun x => r ∈ supports x)
    have hstep : next.card * classes.card ≤ pending.card * (classes.card-d) := by
      apply Nat.le_of_add_le_add_right (b := pending.card*d)
      calc
        _ ≤ next.card*classes.card + classes.card*hit.card :=
          Nat.add_le_add_left hgain _
        _ = pending.card*classes.card := by
          rw [mul_comm classes.card hit.card, ← Nat.add_mul, add_comm, hpart]
        _ = _ := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hd]
    refine ⟨insert r chosen, Finset.insert_subset hr hchosen,
      (Finset.card_insert_le r chosen).trans (by omega), ?_⟩
    change next.card * classes.card^(k+1) ≤ _
    rw [pow_succ, pow_succ]
    calc
      _ = (next.card*classes.card) * classes.card^k := by ac_rfl
      _ ≤ (pending.card*(classes.card-d)) * classes.card^k := Nat.mul_le_mul_right _ hstep
      _ = (pending.card * classes.card^k) * (classes.card-d) := by ac_rfl
      _ ≤ (rows.card * (classes.card-d)^k) * (classes.card-d) := Nat.mul_le_mul_right _ hbound
      _ = _ := by rw [mul_assoc]

/-- A bounded greedy cover is complete as soon as its pending-row bound
falls below one. -/
theorem greedy_cover_complete {X G : Type*} (rows : Finset X) (classes : Finset G)
    (supports : X → Finset G) (d k : ℕ) (hclasses : classes.Nonempty) (hd : d ≤ classes.card)
    (hsub : ∀ x ∈ rows, supports x ⊆ classes)
    (hsize : ∀ x ∈ rows, d ≤ (supports x).card)
    (hsmall : rows.card*(classes.card-d)^k < classes.card^k) :
    ∃ chosen : Finset G, chosen ⊆ classes ∧ chosen.card ≤ k ∧
      ∀ x ∈ rows, ∃ r ∈ chosen, r ∈ supports x := by
  classical
  obtain ⟨chosen, hchosen, hcount, hbound⟩ :=
    greedy_cover_bound rows classes supports d hclasses hd hsub hsize k
  have hzero : (remainingRows rows supports chosen).card = 0 := by
    by_contra hn
    have hp := Nat.mul_le_mul_right (classes.card^k) (Nat.pos_of_ne_zero hn)
    exact (not_le_of_gt hsmall) ((by simpa using hp :
      classes.card^k ≤ (remainingRows rows supports chosen).card * classes.card^k).trans hbound)
  refine ⟨chosen, hchosen, hcount, ?_⟩
  intro x hx
  by_contra! absent
  have inside := (mem_remainingRows rows supports chosen x).mpr ⟨hx, absent⟩
  rw [Finset.card_eq_zero.mp hzero] at inside
  exact Finset.notMem_empty x inside

/-- Specialize the incidence-table proof to all centres and shifts.
A certified prime supplies the common lower bound on each row's support. -/
theorem cover_from_prime_score (w : ι → ℤ) (j p d k : ℕ) [NeZero p]
    (hp : p.Prime) (distinct : Distinct w)
    (hscore : primeScore w j p ≤ (Fintype.card ι).choose j)
    (hd : d ≤ p) (hmin : 2*d ≤ (Fintype.card ι).choose j)
    (small : (2^(Fintype.card ι)*p)*(p-d)^k < p^k) :
    ∃ chosen : Finset (ZMod p), chosen.card ≤ k ∧ Covers w j p chosen := by
  classical
  let rows := (Finset.univ : Finset ((ι → Bool) × ZMod p))
  let classes := (Finset.univ : Finset (ZMod p))
  let sets (row : (ι → Bool) × ZMod p) :=
    (sphere row.1 j).image fun x => (weight w x : ZMod p) + row.2
  have lower (row : (ι → Bool) × ZMod p) : d ≤ (sets row).card := by
    have hs := certified_prime_support w j p hp distinct hscore row.1
    have heq : (sets row).card =
        ((sphere row.1 j).image fun x => (weight w x : ZMod p)).card := by
      change ((sphere row.1 j).image
        ((fun z : ZMod p => z + row.2) ∘ fun x => (weight w x : ZMod p))).card = _
      rw [← Finset.image_image, Finset.card_image_of_injective]
      exact fun _ _ h => add_right_cancel h
    omega
  obtain ⟨chosen, _, hcount, hits⟩ := greedy_cover_complete rows classes sets d k
    Finset.univ_nonempty (by simpa [classes, ZMod.card] using hd)
    (fun _ _ => Finset.subset_univ _) (fun row _ => lower row)
    (by simpa [rows, classes, Fintype.card_prod, Fintype.card_fun, ZMod.card] using small)
  refine ⟨chosen, hcount, fun z s => ?_⟩
  obtain ⟨r, hr, hmatch⟩ := hits (z,s) (Finset.mem_univ _)
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hmatch
  exact ⟨x, (mem_sphere z x j).mp hx, hr⟩

private theorem binomial_two_terms (r d k : ℕ) :
    r^(k+1)+(k+1)*d*r^k ≤ (r+d)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    change r^(k+1+1)+(k+1+1)*d*r^(k+1) ≤ (r+d)^(k+1+1)
    calc
      _ ≤ (r^(k+1)+(k+1)*d*r^k)*(r+d) := by
        calc
          _ ≤ r^(k+1+1)+(k+1+1)*d*r^(k+1)+(k+1)*d*d*r^k := Nat.le_add_right _ _
          _ = _ := by
            rw [show r^(k+1+1)=r^(k+1)*r from pow_succ _ _,
              show r^(k+1)=r^k*r from pow_succ _ _]
            ring
      _ ≤ (r+d)^(k+1)*(r+d) := Nat.mul_le_mul_right _ ih
      _ = _ := (pow_succ _ _).symm

/-- At most t rounds reduce the geometric bound by half when t*d ≥ p.
An integer number e of such blocks suffices for fewer than 2^e rows. -/
theorem enough_greedy_rounds (p d rows t e : ℕ) (hp : 0 < p) (hd : d ≤ p)
    (ht : 0 < t) (he : rows < 2^e) (htd : p ≤ t*d) :
    rows*(p-d)^(t*e) < p^(t*e) := by
  let r := p-d
  have htwo := binomial_two_terms r d (t-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ t), show r+d=p by exact Nat.sub_add_cancel hd] at htwo
  have hpowers : r^t = r^(t-1)*r := by
    calc
      _ = r^(t-1+1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ t)]
      _ = _ := pow_succ _ _
  have half : 2*r^t ≤ p^t := by
    calc
      _ = r^t+r*r^(t-1) := by rw [hpowers]; ring
      _ ≤ r^t+(t*d)*r^(t-1) := Nat.add_le_add_left
        (Nat.mul_le_mul_right _ ((Nat.sub_le p d).trans htd)) _
      _ ≤ _ := htwo
  have blocks : 2^e*r^(t*e) ≤ p^(t*e) := by
    calc
      _ = (2*r^t)^e := by rw [mul_pow, pow_mul]
      _ ≤ (p^t)^e := Nat.pow_le_pow_left half e
      _ = _ := (pow_mul _ _ _).symm
  change rows*r^(t*e) < _
  by_cases hz : r^(t*e) = 0
  · rw [hz, Nat.mul_zero]
    exact Nat.pow_pos hp
  · exact (Nat.mul_lt_mul_of_pos_right he (Nat.pos_of_ne_zero hz)).trans_le blocks

/-- A passing prime yields a cover with an explicit natural round budget. -/
theorem cover_from_prime_score_explicit (w : ι → ℤ) (j p : ℕ) [NeZero p]
    (hp : p.Prime) (distinct : Distinct w) (hK : 2 ≤ (Fintype.card ι).choose j)
    (hscore : primeScore w j p ≤ (Fintype.card ι).choose j) :
    ∃ chosen : Finset (ZMod p),
      chosen.card ≤ (p/((Fintype.card ι).choose j/2)+1)*(Fintype.card ι+Nat.clog 2 p+1) ∧
      Covers w j p chosen := by
  let m := Fintype.card ι
  let K := m.choose j
  let d := K/2
  let t := p/d+1
  let e := m+Nat.clog 2 p+1
  have hd0 : 0 < d := by dsimp [d, K, m]; omega
  have hd2 : 2*d ≤ K := by dsimp [d]; omega
  have cert := certified_prime_support w j p hp distinct hscore (fun _ => false)
  have bnd : ((sphere (fun _ : ι => false) j).image
      fun x => (weight w x : ZMod p)).card ≤ p := by
    simpa only [ZMod.card] using Finset.card_le_univ
      ((sphere (fun _ : ι => false) j).image fun x => (weight w x : ZMod p))
  have hd : d ≤ p := by change K ≤ _ at cert; omega
  have ht : 0 < t := by simp [t]
  have htd : p ≤ t*d := by
    unfold t
    rw [Nat.add_mul, one_mul, mul_comm (p/d) d]
    have hmod := Nat.mod_lt p hd0
    have heq := Nat.mod_add_div p d
    omega
  have he : 2^m*p < 2^e := by
    unfold e
    rw [pow_succ, pow_add]
    have hh := Nat.mul_le_mul_left ((2:ℕ)^m) (Nat.le_pow_clog (by decide : 1 < (2:ℕ)) p)
    have pos : 0 < (2:ℕ)^m * 2^(Nat.clog 2 p) := Nat.mul_pos
      (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    omega
  exact cover_from_prime_score w j p d (t*e) hp distinct hscore hd hd2
    (enough_greedy_rounds p d (2^m*p) t e hp.pos hd ht he htd)

/-- A rotation with cost at most the uniform average. The cost may already
include both sides of the exact join and several target queries. -/
theorem exists_rotation_le_average {G : Type*} [Fintype G] [AddGroup G]
    (cover : Finset G) (price : G → ℕ) :
    ∃ r : G, Fintype.card G * (∑ s ∈ cover, price (s+r)) ≤ cover.card * ∑ r : G, price r := by
  classical
  let gain := fun r => ∑ s ∈ cover, price (s+r)
  have hrot (s : G) : ∑ r : G, price (s+r) = ∑ r : G, price r :=
    Equiv.sum_comp (Equiv.addLeft s) price
  obtain ⟨r, _, hmin⟩ := Finset.exists_min_image Finset.univ gain Finset.univ_nonempty
  refine ⟨r, ?_⟩
  calc
    Fintype.card G * gain r = ∑ _ : G, gain r := by simp
    _ ≤ ∑ t : G, gain t := Finset.sum_le_sum hmin
    _ = _ := by
      simp only [gain]
      rw [Finset.sum_comm]
      simp [hrot]

def log2 (x : ℝ) : ℝ :=
  Real.log x / Real.log 2

def binaryEntropy (q : ℝ) : ℝ :=
  Real.binEntropy q / Real.log 2

private def binomialWeight (m j i : ℕ) : ℕ :=
  m.choose i * j^i * (m-j)^(m-i)

private theorem binomial_weight_step (m j i : ℕ) (hi : i < m) :
    binomialWeight m j (i+1) * ((i+1)*(m-j)) =
      binomialWeight m j i * ((m-i)*j) := by
  unfold binomialWeight
  calc
    _ = (m.choose (i+1)*(i+1)) * (j^i*j) * ((m-j)^(m-(i+1))*(m-j)) := by
      rw [pow_succ j]
      ac_rfl
    _ = _ := by
      rw [Nat.choose_succ_right_eq, ← pow_succ (m-j), show m-(i+1)+1=m-i by omega]
      ac_rfl

private theorem binomial_weight_mode (m j : ℕ) (hj : j < m) (hj0 : 0 < j) :
    ∀ i ≤ m, binomialWeight m j i ≤ binomialWeight m j j := by
  let w := binomialWeight m j
  have steps (i : ℕ) (hi : i < m) :
      (i < j → w i ≤ w (i+1)) ∧ (j ≤ i → w (i+1) ≤ w i) := by
    have ha : (m-i)*j+(i+1)*j=m*j+j := by
      calc
        _ = ((m-i)+i)*j+j := by ring
        _ = _ := by rw [Nat.sub_add_cancel hi.le]
    have hb : (i+1)*(m-j)+(i+1)*j=(i+1)*m := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hj.le]
    have hp₁ : 0 < (m-i)*j := Nat.mul_pos (by omega) hj0
    have hp₂ : 0 < (i+1)*(m-j) := Nat.mul_pos (by omega) (by omega)
    have step : w (i+1)*((i+1)*(m-j)) = w i*((m-i)*j) :=
      binomial_weight_step m j i hi
    constructor
    · intro hij
      have comparison := Nat.mul_le_mul_right m (show i + 1 ≤ j by omega)
      have hcoef : (i+1)*(m-j) ≤ (m-i)*j := by
        rw [mul_comm j m] at comparison
        omega
      apply Nat.le_of_mul_le_mul_right (c := (i+1)*(m-j)) _ hp₂
      rw [step]
      exact Nat.mul_le_mul_left _ hcoef
    · intro hji
      have comparison := Nat.mul_le_mul_right m (show j + 1 ≤ i + 1 by omega)
      rw [Nat.add_mul, one_mul, mul_comm j m] at comparison
      have hcoef : (m-i)*j ≤ (i+1)*(m-j) := by omega
      apply Nat.le_of_mul_le_mul_right (c := (i+1)*(m-j)) _ hp₂
      rw [step]
      exact Nat.mul_le_mul_left _ hcoef
  have rising (k : ℕ) : k ≤ j → ∀ i ≤ k, w i ≤ w k := by
    induction k with
    | zero =>
      intro _ i hi
      have heq : i=0 := by omega
      rw [heq]
    | succ k ih =>
      intro hk i hi
      by_cases hik : i ≤ k
      · exact (ih (by omega) i hik).trans ((steps k (by omega)).1 (by omega))
      · have : i=k+1 := by omega
        simp [this]
  have falling (i : ℕ) : i ≤ m → j ≤ i → w i ≤ w j := by
    induction i with
    | zero =>
      intro _ hh
      have heq : j=0 := by omega
      rw [heq]
    | succ i ih =>
      intro hi hji
      by_cases h : j ≤ i
      · exact ((steps i (by omega)).2 h).trans (ih (by omega) h)
      · have : j=i+1 := by omega
        simp [this]
  intro i hi
  rcases le_total i j with h | h
  · exact rising j le_rfl i h
  · exact falling i hi h

/-- Integer forms of the upper and lower binomial mass bounds. -/
theorem binomial_mode_bounds (m j : ℕ) (hj : j < m) (hj0 : 0 < j) :
    binomialWeight m j j ≤ m^m ∧ m^m ≤ (m+1)*binomialWeight m j j := by
  have hsum : ∑ i ∈ Finset.range (m+1), binomialWeight m j i = m^m := by
    simp only [binomialWeight]
    have h := add_pow j (m-j) m
    rw [Nat.add_sub_of_le hj.le] at h
    rw [h]
    exact Finset.sum_congr rfl fun i _ => by ac_rfl
  rw [← hsum]
  constructor
  · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  · calc
      _ ≤ ∑ _ ∈ Finset.range (m+1), binomialWeight m j j := by
        exact Finset.sum_le_sum fun i hi => binomial_weight_mode m j hj hj0 i (by simpa using hi)
      _ = _ := by simp

/-- Finite two-sided entropy estimate, with an explicit log₂(m+1) error. -/
theorem binomial_entropy_estimate (m j : ℕ) (hj : j < m) (hj0 : 0 < j) :
    let q : ℝ := (j:ℝ)/m
    (m:ℝ)*binaryEntropy q-log2 ((m:ℝ)+1) ≤ log2 (m.choose j) ∧
      log2 (m.choose j) ≤ (m:ℝ)*binaryEntropy q := by
  dsimp only
  have hm : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  have jpos : (0:ℝ)<j := by exact_mod_cast hj0
  have jr : (j:ℝ)<m := by exact_mod_cast hj
  have ps : (0:ℝ)<m-j := by linarith
  have pk : (0:ℝ)<(m.choose j : ℕ) := by exact_mod_cast Nat.choose_pos hj.le
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let W : ℝ := (m.choose j : ℕ)*(j:ℝ)^j*((m:ℝ)-j)^(m-j)
  have hw : 0<W := by dsimp [W]; positivity
  have hW : W = (binomialWeight m j j : ℕ) := by
    simp [W, binomialWeight, Nat.cast_sub hj.le]
  obtain ⟨a,b⟩ := binomial_mode_bounds m j hj hj0
  have a' : W ≤ (m:ℝ)^m := by rw [hW]; exact_mod_cast a
  have b' : (m:ℝ)^m ≤ ((m:ℝ)+1)*W := by rw [hW]; exact_mod_cast b
  have alog := Real.log_le_log hw a'
  have blog := Real.log_le_log (pow_pos hm m) b'
  have logW : Real.log W =
      Real.log (m.choose j) + (j:ℝ)*Real.log j + ((m:ℝ)-j)*Real.log ((m:ℝ)-j) := by
    unfold W
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul pk.ne' (by positivity),
      Real.log_pow, Real.log_pow, Nat.cast_sub hj.le]
  rw [logW, Real.log_pow] at alog
  rw [Real.log_mul (by positivity) hw.ne', logW, Real.log_pow] at blog
  have complement : (1:ℝ)-(j:ℝ)/m = ((m:ℝ)-j)/m := by field_simp
  have H :
      (m:ℝ)*Real.binEntropy ((j:ℝ)/m) =
        (m:ℝ)*Real.log m - (j:ℝ)*Real.log j - ((m:ℝ)-j)*Real.log ((m:ℝ)-j) := by
    unfold Real.binEntropy
    rw [complement, Real.log_inv, Real.log_inv, Real.log_div jpos.ne' hm.ne',
      Real.log_div ps.ne' hm.ne']
    field_simp
    ring
  simp only [binaryEntropy, log2, ← mul_div_assoc, H, ← sub_div]
  constructor <;> apply (div_le_div_iff_of_pos_right hln).mpr <;> linarith

theorem div_lt_log2_of_pow_lt {a b : ℕ} {x : ℝ} (hb : 0 < b)
    (h : (2 : ℝ)^a < x^b) : (a : ℝ)/b < log2 x := by
  unfold log2
  have hlog := Real.log_lt_log (by positivity : 0 < (2 : ℝ)^a) h
  rw [Real.log_pow, Real.log_pow] at hlog
  apply (div_lt_div_iff₀ (by exact_mod_cast hb) (Real.log_pos (by norm_num))).mpr
  simpa only [mul_comm] using hlog

theorem log2_lt_div_of_pow_lt {a b : ℕ} {x : ℝ} (hb : 0 < b) (hx : 0 < x)
    (h : x^b < (2 : ℝ)^a) : log2 x < (a : ℝ)/b := by
  unfold log2
  have hlog := Real.log_lt_log (pow_pos hx b) h
  rw [Real.log_pow, Real.log_pow] at hlog
  apply (div_lt_div_iff₀ (Real.log_pos (by norm_num)) (by exact_mod_cast hb)).mpr
  simpa only [mul_comm] using hlog

def radiusFraction : ℝ := 67/250

def prefixFraction : ℝ := 117709/500000

def entropy : ℝ :=
  radiusFraction * log2 (1/radiusFraction) +
    (1-radiusFraction) * log2 (1/(1-radiusFraction))

private theorem binaryEntropy_radius_eq : binaryEntropy radiusFraction = entropy := by
  unfold binaryEntropy Real.binEntropy entropy log2
  simp only [one_div]
  ring

private theorem binEntropy_diff_le (q s : ℝ) (hq : 1/8 ≤ q) (hqs : q ≤ s)
    (hs : s ≤ 1/2) :
    |Real.binEntropy s-Real.binEntropy q| ≤ (3*Real.log 2)*(s-q) := by
  have hx0 {x : ℝ} (hx : x ∈ Set.Icc q s) : 0<x := by linarith [hx.1]
  have hx1 {x : ℝ} (hx : x ∈ Set.Icc q s) : x<1 := by linarith [hx.2]
  have bnd {x : ℝ} (hx : x ∈ Set.Ico q s) :
      ‖Real.log (1-x)-Real.log x‖ ≤ 3*Real.log 2 := by
    have hX : x ∈ Set.Icc q s := ⟨hx.1,hx.2.le⟩
    have h₀ := hx0 hX
    have h₁ : 0<1-x := by linarith [hx1 hX]
    have hn : 0 ≤ Real.log (1-x)-Real.log x := sub_nonneg.mpr
      (Real.log_le_log h₀ (by linarith [hx.2]))
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    have log₀ := Real.log_le_log h₁ (show 1-x≤1 by linarith)
    have log₁ := Real.log_le_log (show 0 < (1/8:ℝ) by norm_num) (hq.trans hx.1)
    rw [Real.log_one] at log₀
    have eight : Real.log (1/8:ℝ) = -3*Real.log 2 := by
      rw [show (1/8:ℝ)=((2:ℝ)^3)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
      norm_num
    rw [eight] at log₁
    linarith
  have estimate := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := Real.binEntropy) (a := q) (b := s)
    (f' := fun x => Real.log (1-x)-Real.log x)
    (fun x hx => (Real.hasDerivAt_binEntropy (hx0 hx).ne' (hx1 hx).ne).hasDerivWithinAt)
    (fun _ hx => bnd hx) s (Set.right_mem_Icc.mpr hqs)
  simpa only [Real.norm_eq_abs] using estimate

/-- The draft's rounded radius costs at most three additional bits. -/
theorem rounded_binomial_entropy (m j : ℕ) (hj0 : 0 < j)
    (hj : radiusFraction*(m:ℝ)-1 ≤ j ∧ (j:ℝ) ≤ radiusFraction*m) :
    let E := log2 ((m:ℝ)+1)+3
    entropy*(m:ℝ)-E ≤ log2 (m.choose j) ∧ log2 (m.choose j) ≤ entropy*m+E := by
  have hs : radiusFraction ≤ 1/2 := by norm_num [radiusFraction]
  have hm : (0:ℝ)<m := by
    by_contra! h
    have hm0 : (m:ℝ)=0 := le_antisymm h (by positivity)
    have hj' := hj.2
    rw [hm0,mul_zero] at hj'
    have hj'' : (0:ℝ)<j := by exact_mod_cast hj0
    linarith
  have hjs : j < m := by
    have ha := mul_le_mul_of_nonneg_right hs hm.le
    exact_mod_cast (show (j:ℝ)<m by linarith [hj.2])
  let q : ℝ := (j:ℝ)/m
  have hqs : q ≤ radiusFraction := (div_le_iff₀ hm).mpr hj.2
  have hm_q : (m:ℝ)*q = j := by unfold q; field_simp
  have jone : (1:ℝ)≤j := by exact_mod_cast hj0
  have qbound : (1/8:ℝ) ≤ q := by
    apply (le_div_iff₀ hm).mpr
    have h := hj.1
    norm_num [radiusFraction] at h
    linarith
  have close : (m:ℝ)*(radiusFraction-q) ≤ 1 := by
    calc
      _ = radiusFraction*(m:ℝ)-j := by rw [mul_sub, hm_q]; ring
      _ ≤ 1 := by linarith [hj.1]
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have H := binEntropy_diff_le q radiusFraction qbound hqs hs
  have diff : |entropy-binaryEntropy q| ≤ 3*(radiusFraction-q) := by
    rw [← binaryEntropy_radius_eq]
    simp only [binaryEntropy, ← sub_div, abs_div, abs_of_pos hln]
    apply (div_le_iff₀ hln).mpr
    convert H using 1
    ring
  have hdis := mul_le_mul_of_nonneg_left diff hm.le
  have hup := mul_le_mul_of_nonneg_left close (by norm_num : (0:ℝ)≤3)
  have abs_m : |(m:ℝ)*(entropy-binaryEntropy q)| ≤ 3 := by
    rw [abs_mul, abs_of_pos hm]
    linarith
  obtain ⟨a,b⟩ := abs_le.mp abs_m
  have hE : 0 ≤ log2 ((m:ℝ)+1) :=
    div_nonneg (Real.log_nonneg (by linarith)) hln.le
  obtain ⟨lo,hi⟩ := binomial_entropy_estimate m j hjs hj0
  change (m:ℝ)*binaryEntropy q-log2 ((m:ℝ)+1) ≤ _ at lo
  change log2 (m.choose j) ≤ (m:ℝ)*binaryEntropy q at hi
  dsimp only
  constructor <;> linarith

set_option maxRecDepth 2048 in
set_option maxHeartbeats 4000000 in
set_option exponentiation.threshold 2048 in
theorem entropy_bounds : (8385776 : ℝ)/10000000 < entropy ∧ entropy < (8385805 : ℝ)/10000000 := by
  have lo₁ := div_lt_log2_of_pow_lt (a := 1856) (b := 977) (x := (250 : ℝ)/67)
    (by decide) (by norm_num)
  have hi₁ := log2_lt_div_of_pow_lt (a := 625) (b := 329) (x := (250 : ℝ)/67)
    (by decide) (by norm_num) (by norm_num)
  have lo₂ := div_lt_log2_of_pow_lt (a := 275) (b := 611) (x := (250 : ℝ)/183)
    (by decide) (by norm_num)
  have hi₂ := log2_lt_div_of_pow_lt (a := 266) (b := 591) (x := (250 : ℝ)/183)
    (by decide) (by norm_num) (by norm_num)
  norm_num [entropy, radiusFraction]
  constructor <;> linarith

set_option exponentiation.threshold 2048 in
/-- The five exponent inequalities in the draft, with the prime stage
split into its two summands. This theorem uses the real logarithm. -/
theorem exponent_budget :
    let s := radiusFraction
    let α := prefixFraction
    let H := entropy
    let c : ℝ := 432838/1000000
    α * log2 3 < c ∧ α * (2*H) < c ∧
    α * (1+H) < c ∧
    1/4 + α*(H+s)/4 < c ∧
    1/4 + α*(1/2+3*s/4-H/4) < c ∧
    1/2 - α*(H-s)/2 < c := by
  have h₃ := log2_lt_div_of_pow_lt (a := 317) (b := 200) (x := 3)
    (by decide) (by norm_num) (by norm_num)
  obtain ⟨hl, hh⟩ := entropy_bounds
  dsimp only
  unfold radiusFraction prefixFraction
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Logarithms of the record and operand volumes. The prime stage is split
into its two additive terms. Polynomial overhead is charged separately. -/
def stageLogVolumes (n m j ℓ h : ℝ) : Fin 6 → ℝ :=
  ![m*log2 3, 2*h, m+h, (m+ℓ)/2+1, m/2+j+(n-m-ℓ)/2+1, (n+j-h)/2+2]

/-- Transfer the exponent certificate to finite, rounded parameters.
Here h is log₂ K, and E bounds the binomial entropy error after rounding. -/
theorem rounded_stage_budget (n m j ℓ h E : ℝ)
    (hn : 0 ≤ n) (hE : 0 ≤ E)
    (hm : prefixFraction*n-1 ≤ m ∧ m ≤ prefixFraction*n)
    (hj : radiusFraction*m-1 ≤ j ∧ j ≤ radiusFraction*m)
    (hh : entropy*m-E ≤ h ∧ h ≤ entropy*m+E)
    (hℓ : (n-2*m+h+j)/2-1 ≤ ℓ ∧ ℓ ≤ (n-2*m+h+j)/2) :
    ∀ i, stageLogVolumes n m j ℓ h i ≤ (432838/1000000 : ℝ)*n+2*E+4 := by
  have hs : 0 ≤ radiusFraction := by norm_num [radiusFraction]
  have hs' : radiusFraction ≤ 1 := by norm_num [radiusFraction]
  have hlog : 0 ≤ log2 3 := by unfold log2; positivity
  obtain ⟨el,eu⟩ := entropy_bounds
  have e0 : 0 ≤ entropy := by linarith
  have e1 : entropy ≤ 1 := by linarith
  have e2 : radiusFraction ≤ entropy := by unfold radiusFraction; linarith
  have coeff₄ : 0 ≤ (1/2+3*radiusFraction/4-entropy/4 : ℝ) := by linarith
  have coeff₅ : 0 ≤ (entropy-radiusFraction)/2 := by linarith
  have coeff₅' : (entropy-radiusFraction)/2 ≤ 1 := by linarith
  obtain ⟨c₀,c₁,c₂,c₃,c₄,c₅⟩ := exponent_budget
  have l₀ := mul_le_mul_of_nonneg_left hm.2 hlog
  have l₁ := mul_le_mul_of_nonneg_left hm.2 e0
  have l₂ := mul_le_mul_of_nonneg_left hm.2 hs
  have l₄ := mul_le_mul_of_nonneg_left hm.2 coeff₄
  have l₅ := mul_le_mul_of_nonneg_left hm.1 coeff₅
  intro i
  fin_cases i
  · change m*log2 3 ≤ _
    have b := mul_le_mul_of_nonneg_right c₀.le hn
    linarith
  · change 2*h ≤ _
    have b := mul_le_mul_of_nonneg_right c₁.le hn
    linarith [hh.2]
  · change m+h ≤ _
    have b := mul_le_mul_of_nonneg_right c₂.le hn
    linarith [hm.2, hh.2]
  · change (m+ℓ)/2+1 ≤ _
    have b := mul_le_mul_of_nonneg_right c₃.le hn
    linarith [hj.2, hh.2, hℓ.2]
  · change m/2+j+(n-m-ℓ)/2+1 ≤ _
    have b := mul_le_mul_of_nonneg_right c₄.le hn
    linarith [hj.2, hh.1, hℓ.1]
  · change (n+j-h)/2+2 ≤ _
    have b := mul_le_mul_of_nonneg_right c₅.le hn
    linarith [hj.2, hh.1]

/-- Runtime assembly under explicit per-stage cost contracts. This bounds
the sum of the charged stages; it does not supply the primitive contracts. -/
theorem sum_of_stage_costs (n m j ℓ h E overhead : ℝ) (cost : Fin 6 → ℝ)
    (hn : 0 ≤ n) (hE : 0 ≤ E) (hp : 0 ≤ overhead)
    (hm : prefixFraction*n-1 ≤ m ∧ m ≤ prefixFraction*n)
    (hj : radiusFraction*m-1 ≤ j ∧ j ≤ radiusFraction*m)
    (hh : entropy*m-E ≤ h ∧ h ≤ entropy*m+E)
    (hℓ : (n-2*m+h+j)/2-1 ≤ ℓ ∧ ℓ ≤ (n-2*m+h+j)/2)
    (contract : ∀ i, cost i ≤ overhead*(2:ℝ)^(stageLogVolumes n m j ℓ h i)) :
    ∑ i : Fin 6, cost i ≤ 6*overhead*(2:ℝ)^((432838/1000000 : ℝ)*n+2*E+4) := by
  have limits := rounded_stage_budget n m j ℓ h E hn hE hm hj hh hℓ
  calc
    _ ≤ ∑ _ : Fin 6, overhead*(2:ℝ)^((432838/1000000 : ℝ)*n+2*E+4) := by
      apply Finset.sum_le_sum
      intro i _
      exact (contract i).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (limits i)) hp)
    _ = _ := by simp; ring

private theorem two_rpow_log2 {x : ℝ} (hx : 0 < x) : (2:ℝ)^log2 x = x := by
  have ln2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), log2, mul_div_cancel₀, Real.exp_log hx]
  exact ln2

/-- Runtime assembly with the entropy error eliminated. The overhead
multiplier still represents the primitive implementation cost contracts. -/
theorem sum_of_stage_costs_binomial (n m j : ℕ) (ℓ overhead : ℝ) (cost : Fin 6 → ℝ)
    (hj0 : 0<j) (hp : 0≤overhead)
    (hm : prefixFraction*(n:ℝ)-1 ≤ m ∧ (m:ℝ) ≤ prefixFraction*n)
    (hj : radiusFraction*(m:ℝ)-1 ≤ j ∧ (j:ℝ) ≤ radiusFraction*m)
    (hℓ : ((n:ℝ)-2*m+log2 (m.choose j)+j)/2-1 ≤ ℓ ∧
      ℓ ≤ ((n:ℝ)-2*m+log2 (m.choose j)+j)/2)
    (contract : ∀ i, cost i ≤ overhead*(2:ℝ)^(stageLogVolumes n m j ℓ (log2 (m.choose j)) i)) :
    ∑ i : Fin 6, cost i ≤ 6144*overhead*((m:ℝ)+1)^2*(2:ℝ)^((432838/1000000:ℝ)*n) := by
  let E := log2 ((m:ℝ)+1)+3
  have hE : 0≤E := by
    have h := div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m] : (1:ℝ)≤(m:ℝ)+1))
      (Real.log_pos (by norm_num : (1:ℝ)<2)).le
    change 0≤log2 ((m:ℝ)+1)+3
    exact add_nonneg h (by norm_num)
  have hs := sum_of_stage_costs n m j ℓ (log2 (m.choose j)) E overhead cost (by positivity)
    hE hp hm hj (rounded_binomial_entropy m j hj0 hj) hℓ contract
  have hexp : (432838/1000000:ℝ)*n+2*E+4 =
      ((432838/1000000:ℝ)*n+log2 ((m:ℝ)+1)*2)+10 := by unfold E; ring
  have base : (0:ℝ)<2 := by norm_num
  have ten : (2:ℝ)^(10:ℝ) = 1024 := by
    rw [show (10:ℝ)=(10:ℕ) from rfl, Real.rpow_natCast]
    norm_num
  rw [hexp, Real.rpow_add base, Real.rpow_add base,
    Real.rpow_mul base.le (log2 ((m:ℝ)+1)) 2,
    two_rpow_log2 (by positivity : (0:ℝ)<(m:ℝ)+1), Real.rpow_two, ten] at hs
  exact hs.trans_eq (by ring)

def prefixLength (n : ℕ) : ℕ := 117709*n/500000

def layerRadius (m : ℕ) : ℕ := 67*m/250

def outsideLeft (n m j : ℕ) : ℕ :=
  (n-2*m+(m.choose j).log2+j)/2

private theorem div_rounding (a b : ℕ) (hb : 0<b) :
    (a:ℝ)/b-1 ≤ (a/b:ℕ) ∧ ((a/b:ℕ):ℝ) ≤ (a:ℝ)/b := by
  have bp : (0:ℝ)<b := by exact_mod_cast hb
  have low := Nat.div_mul_le_self a b
  have upper : a < (a/b+1)*b := by
    rw [Nat.add_mul, one_mul, mul_comm (a/b) b]
    have mlt := Nat.mod_lt a hb
    have eq := Nat.mod_add_div a b
    omega
  constructor
  · have h : (a:ℝ)/b < ((a/b:ℕ):ℝ)+1 := by
      apply (div_lt_iff₀ bp).mpr
      exact_mod_cast upper
    linarith
  · apply (le_div_iff₀ bp).mpr
    exact_mod_cast low

private theorem log2_rounding (k : ℕ) (hk : 0<k) :
    (k.log2:ℝ) ≤ log2 k ∧ log2 k < (k.log2:ℝ)+1 := by
  have a := (Nat.le_log2 hk.ne').mp (show k.log2≤k.log2 from le_rfl)
  have b := (Nat.log2_lt hk.ne').mp (show k.log2<k.log2+1 by omega)
  have a' : (2:ℝ)^k.log2 ≤ k := by exact_mod_cast a
  have b' : (k:ℝ)<(2:ℝ)^(k.log2+1) := by exact_mod_cast b
  have la := Real.log_le_log (by positivity : (0:ℝ)<(2:ℝ)^k.log2) a'
  have lb := Real.log_lt_log (by exact_mod_cast hk) b'
  rw [Real.log_pow] at la
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at lb
  have pos := Real.log_pos (by norm_num : (1:ℝ)<2)
  exact ⟨(le_div_iff₀ pos).mpr la, (div_lt_iff₀ pos).mpr lb⟩

/-- The executable choices of prefix size, radius and outside split
satisfy the rounding hypotheses of the stage-volume certificate. -/
theorem draft_parameters_rounding (n : ℕ) (hn : 17≤n) :
    let m := prefixLength n
    let j := layerRadius m
    let ℓ := outsideLeft n m j
    0<j ∧ (prefixFraction*(n:ℝ)-1 ≤ m ∧ (m:ℝ) ≤ prefixFraction*n) ∧
      (radiusFraction*(m:ℝ)-1 ≤ j ∧ (j:ℝ) ≤ radiusFraction*m) ∧
      (((n:ℝ)-2*m+log2 (m.choose j)+j)/2-1 ≤ ℓ ∧
        (ℓ:ℝ) ≤ ((n:ℝ)-2*m+log2 (m.choose j)+j)/2) := by
  dsimp only
  let m := prefixLength n
  let j := layerRadius m
  let K := m.choose j
  let u := n-2*m+K.log2+j
  have mwide : 4*m ≤ n := by unfold m prefixLength; omega
  have narrow : 2*m ≤ n := by omega
  have jpos : 0<j := by unfold j layerRadius m prefixLength; omega
  have jle : j≤m := by unfold j layerRadius; omega
  have hm : prefixFraction*(n:ℝ)-1 ≤ m ∧ (m:ℝ) ≤ prefixFraction*n := by
    simpa [m, prefixLength, prefixFraction, div_mul_eq_mul_div] using
      div_rounding (117709*n) 500000 (by decide)
  have hj : radiusFraction*(m:ℝ)-1 ≤ j ∧ (j:ℝ) ≤ radiusFraction*m := by
    simpa [j, layerRadius, radiusFraction, div_mul_eq_mul_div] using
      div_rounding (67*m) 250 (by decide)
  have hu : (u:ℝ)=(n:ℝ)-2*m+(K.log2:ℝ)+j := by
    simp [u, Nat.cast_sub narrow]
  have rem : (u%2:ℕ) ≤ 1 := by omega
  have eq : ((u%2:ℕ):ℝ)+2*((u/2:ℕ):ℝ)=u := by
    exact_mod_cast Nat.mod_add_div u 2
  have rem' : ((u%2:ℕ):ℝ)≤1 := by exact_mod_cast rem
  have rem0 : 0≤((u%2:ℕ):ℝ) := by positivity
  obtain ⟨low,high⟩ := log2_rounding K (Nat.choose_pos jle)
  refine ⟨jpos,hm,hj,?_⟩
  change (((n:ℝ)-2*m+log2 K+j)/2-1 ≤ (u/2:ℕ)) ∧
    ((u/2:ℕ):ℝ) ≤ ((n:ℝ)-2*m+log2 K+j)/2
  constructor <;> linarith

/-- Finite runtime envelope at the algorithm's exact integer parameters.
The only cost hypotheses are the stage contracts and their overhead. -/
theorem draft_runtime_envelope (n : ℕ) (hn : 17≤n) (overhead : ℝ) (hp : 0≤overhead)
    (cost : Fin 6 → ℝ)
    (contract : let m := prefixLength n; let j := layerRadius m; let ℓ := outsideLeft n m j
      ∀ i, cost i ≤ overhead*(2:ℝ)^(stageLogVolumes n m j ℓ (log2 (m.choose j)) i)) :
    ∑ i : Fin 6, cost i ≤
      6144*overhead*((prefixLength n:ℝ)+1)^2*(2:ℝ)^((432838/1000000:ℝ)*n) := by
  obtain ⟨jpos,hm,hj,hℓ⟩ := draft_parameters_rounding n hn
  exact sum_of_stage_costs_binomial n (prefixLength n) _ _ overhead cost jpos hp hm hj hℓ contract

namespace Executable

private def mapVisited {α β : Type} (f : α → β) : List α → List β × ℕ
  | [] => ([],0)
  | a::as =>
    let (rows,visits) := mapVisited f as
    (f a::rows,visits+1)

private def appendVisited {α : Type} (right : List α) : List α → List α × ℕ
  | [] => (right,0)
  | a::as =>
    let (rows,visits) := appendVisited right as
    (a::rows,visits+1)

private theorem map_visited {α β : Type} (f : α → β) (rows : List α) :
    mapVisited f rows = (rows.map f, rows.length) := by
  induction rows with
  | nil => rfl
  | cons a as ih => simp [mapVisited, ih]

private theorem append_visited {α : Type} (right rows : List α) :
    appendVisited right rows = (rows++right,rows.length) := by
  induction rows with
  | nil => rfl
  | cons a as ih => simp [appendVisited, ih]

private def omitHead (row : ℤ × ℕ) : ℤ × ℕ :=
  (row.1,2*row.2)

private def takeHead (x : ℤ) (row : ℤ × ℕ) : ℤ × ℕ :=
  (x+row.1,2*row.2+1)

/-- Executable binary partial-list generator. The count records actual
input-row visits in the two map passes and the append at each level. -/
def binaryRecords : List ℤ → List (ℤ × ℕ) × ℕ
  | [] => ([(0,0)],0)
  | x::xs =>
    let (suffix, old) := binaryRecords xs
    let (no, skip) := mapVisited omitHead suffix
    let (yes, take) := mapVisited (takeHead x) suffix
    let (rows, join) := appendVisited yes no
    (rows,old+skip+take+join)

private theorem binary_records_step (x : ℤ) (xs : List ℤ) :
    binaryRecords (x::xs) = (((binaryRecords xs).1.map omitHead)++
      ((binaryRecords xs).1.map (takeHead x)),(binaryRecords xs).2+3*(binaryRecords xs).1.length) := by
  rw [binaryRecords]
  cases hs : binaryRecords xs with
  | mk suffix old =>
    simp only [map_visited, append_visited, List.length_map]
    congr 1
    omega

theorem binary_records_length (weights : List ℤ) :
    (binaryRecords weights).1.length = 2^weights.length := by
  induction weights with
  | nil => rfl
  | cons x xs ih =>
    rw [binary_records_step]
    simp only [List.length_append, List.length_map, ih, List.length_cons, pow_succ]
    omega

/-- The instrumented executable's exact visit count, including both map
passes and the append. -/
theorem binary_records_visits (weights : List ℤ) :
    (binaryRecords weights).2 + 3 = 3*2^weights.length := by
  induction weights with
  | nil => rfl
  | cons x xs ih =>
    rw [binary_records_step]
    simp only [binary_records_length, List.length_cons, pow_succ]
    omega

def selectedWeight : List ℤ → ℕ → ℤ
  | [],_ => 0
  | x::xs,k => (if k%2=1 then x else 0)+selectedWeight xs (k/2)

/-- Each executable row has the exact key for its mask, and every
in-range binary mask occurs. -/
theorem binary_records_correct (weights : List ℤ) (s : ℤ) (k : ℕ) :
    (s,k) ∈ (binaryRecords weights).1 ↔
      k<2^weights.length ∧ s=selectedWeight weights k := by
  induction weights generalizing s k with
  | nil => simp [binaryRecords, selectedWeight, Nat.lt_one_iff, and_comm]
  | cons x xs ih =>
    rw [binary_records_step]
    simp only [List.mem_append, List.mem_map, Prod.exists, omitHead, takeHead,
      Prod.mk.injEq, List.length_cons, pow_succ]
    constructor
    · rintro (⟨a,b,r,rfl,rfl⟩|⟨a,b,r,rfl,rfl⟩)
      · obtain ⟨hb, rfl⟩ := (ih a b).mp r
        exact ⟨by omega, by simp [selectedWeight]⟩
      · obtain ⟨hb, rfl⟩ := (ih a b).mp r
        refine ⟨by omega, ?_⟩
        simp only [selectedWeight]
        rw [show (2*b+1)%2=1 by omega, show (2*b+1)/2=b by omega, if_pos rfl]
    · rintro ⟨hk,rfl⟩
      have bound : k/2 < 2^xs.length := by omega
      have row := (ih (selectedWeight xs (k/2)) (k/2)).mpr ⟨bound,rfl⟩
      by_cases h : k%2=1
      · right
        exact ⟨_,_,row, by simp [selectedWeight,h], by omega⟩
      · left
        exact ⟨_,_,row, by simp [selectedWeight,h], by omega⟩

theorem selected_weight_magnitude (weights : List ℤ) (k : ℕ) :
    |selectedWeight weights k| ≤ (weights.map fun x : ℤ => |x|).sum := by
  induction weights generalizing k with
  | nil => simp [selectedWeight]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, selectedWeight]
    refine (abs_add_le _ _).trans (add_le_add ?_ (ih _))
    split <;> simp

/-- The binary generator meets the left partial-list visit contract when
the two blocks are both split in half. -/
theorem left_half_visit_contract (weights : List ℤ) (m ℓ : ℕ)
    (h : weights.length ≤ (m+1)/2+(ℓ+1)/2) :
    ((binaryRecords weights).2 : ℝ) ≤
      3*(2:ℝ)^(((m:ℝ)+ℓ)/2+1) := by
  have hM : ((m+1)/2)*2≤m+1 := Nat.div_mul_le_self _ _
  have hL : ((ℓ+1)/2)*2≤ℓ+1 := Nat.div_mul_le_self _ _
  have hlen : 2*weights.length ≤ m+ℓ+2 := by omega
  have hl : (weights.length:ℝ)≤((m:ℝ)+ℓ)/2+1 := by
    have a : (2:ℝ)*weights.length ≤ (m:ℝ)+ℓ+2 := by exact_mod_cast hlen
    linarith
  have hv : (binaryRecords weights).2 ≤ 3*2^weights.length := by
    have := binary_records_visits weights
    omega
  have hv' : ((binaryRecords weights).2:ℝ) ≤ 3*(2:ℝ)^weights.length := by exact_mod_cast hv
  refine hv'.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hl

private abbrev SignedRow := ℤ × ℕ × ℕ

private abbrev RightRow := ℤ × ℕ × ℕ × ℕ

private def signedHead (shift : ℤ) (positive negative : ℕ) (r : SignedRow) : SignedRow :=
  (r.1+shift, 2*r.2.1+positive, 2*r.2.2+negative)

/-- Executable signed-prefix generator with a cardinality cap, storing
plus and minus masks and charging each map or append row visit. -/
def signedRecords : List ℤ → ℕ → List SignedRow × ℕ
  | [], _ => ([(0,0,0)],0)
  | _::_, 0 => ([(0,0,0)],0)
  | x::xs, j+1 =>
    let absent := signedRecords xs (j+1)
    let present := signedRecords xs j
    let zero := mapVisited (signedHead 0 0 0) absent.1
    let plus := mapVisited (signedHead x 1 0) present.1
    let minus := mapVisited (signedHead (-x) 0 1) present.1
    let signs := appendVisited minus.1 plus.1
    let rows := appendVisited signs.1 zero.1
    (rows.1, absent.2+present.2+zero.2+plus.2+minus.2+signs.2+rows.2)

private theorem signed_records_step (x : ℤ) (xs : List ℤ) (j : ℕ) :
    (signedRecords (x::xs) (j+1)).1.length =
      (signedRecords xs (j+1)).1.length+2*(signedRecords xs j).1.length ∧
    (signedRecords (x::xs) (j+1)).2 =
      (signedRecords xs (j+1)).2+(signedRecords xs j).2+
        2*(signedRecords xs (j+1)).1.length+3*(signedRecords xs j).1.length := by
  simp only [signedRecords, map_visited, append_visited, List.length_append, List.length_map]
  omega

theorem signed_records_length (weights : List ℤ) (j : ℕ) :
    (signedRecords weights j).1.length ≤ 2^(weights.length+j) := by
  induction weights generalizing j with
  | nil => simpa [signedRecords] using (Nat.one_le_pow j 2 (by decide))
  | cons x xs ih =>
    cases j with
    | zero => simpa [signedRecords] using (Nat.one_le_pow (xs.length+1) 2 (by decide))
    | succ j =>
      have step := (signed_records_step x xs j).1
      have a := ih (j+1)
      have b := ih j
      rw [show xs.length+(j+1)=xs.length+j+1 by omega, pow_succ] at a
      rw [step, List.length_cons, show xs.length+1+(j+1)=(xs.length+j+1)+1 by omega, pow_succ, pow_succ]
      omega

theorem signed_records_visits_by_length (weights : List ℤ) (j : ℕ) :
    (signedRecords weights j).2 ≤ 3*weights.length*(signedRecords weights j).1.length := by
  induction weights generalizing j with
  | nil => simp [signedRecords]
  | cons x xs ih =>
    cases j with
    | zero => simp [signedRecords]
    | succ j =>
      let a := (signedRecords xs (j+1)).1.length
      let b := (signedRecords xs j).1.length
      have A := ih (j+1)
      have B := ih j
      rw [(signed_records_step x xs j).2,(signed_records_step x xs j).1,List.length_cons]
      change (signedRecords xs (j+1)).2+(signedRecords xs j).2+2*a+3*b ≤
        3*(xs.length+1)*(a+2*b)
      calc
        _ ≤ 3*xs.length*a+3*xs.length*b+2*a+3*b := by
          change (signedRecords xs (j+1)).2 ≤ 3*xs.length*a at A
          change (signedRecords xs j).2 ≤ 3*xs.length*b at B
          omega
        _ ≤ _ := by
          have enlarge : 3*(xs.length+1)*(a+2*b) =
              (3*xs.length*a+3*xs.length*b+2*a+3*b)+(a+(3*xs.length+3)*b) := by ring
          rw [enlarge]
          exact Nat.le_add_right _ _

theorem signed_records_visits (weights : List ℤ) (j : ℕ) :
    (signedRecords weights j).2 ≤ 3*weights.length*2^(weights.length+j) :=
  (signed_records_visits_by_length weights j).trans
    (Nat.mul_le_mul_left _ (signed_records_length weights j))

private def crossVisited {α β γ : Type} (f : α → β → γ) (bs : List β) :
    List α → List γ × ℕ
  | [] => ([],0)
  | a::as =>
    let block := mapVisited (f a) bs
    let tail := crossVisited f bs as
    let output := appendVisited tail.1 block.1
    (output.1,block.2+tail.2+output.2)

private theorem cross_visited_counts {α β γ : Type} (f : α → β → γ)
    (as : List α) (bs : List β) :
    (crossVisited f bs as).1.length=as.length*bs.length ∧
      (crossVisited f bs as).2=2*(as.length*bs.length) := by
  induction as with
  | nil => simp [crossVisited]
  | cons a as ih =>
    simp only [crossVisited, map_visited, append_visited, List.length_append, List.length_map,
      List.length_cons, ih.1, ih.2]
    constructor <;> ring

/-- Combine a capped signed prefix and a binary outside block into
the actual partial right list. -/
def rightPartialRecords (prefixWeights outsideWeights : List ℤ) (j : ℕ) :
    List RightRow × ℕ :=
  let signed := signedRecords prefixWeights j
  let outside := binaryRecords outsideWeights
  let output := crossVisited (fun (a : SignedRow) (b : ℤ × ℕ) => (a.1+b.1,a.2.1,a.2.2,b.2))
    outside.1 signed.1
  (output.1,signed.2+outside.2+output.2)

/-- The executable right partial list meets the record-volume bound. -/
theorem right_partial_records_length (prefixWeights outsideWeights : List ℤ) (j : ℕ) :
    (rightPartialRecords prefixWeights outsideWeights j).1.length ≤
      2^(prefixWeights.length+j+outsideWeights.length) := by
  unfold rightPartialRecords
  rw [(cross_visited_counts _ _ _).1, binary_records_length, pow_add]
  exact Nat.mul_le_mul_right _ (signed_records_length prefixWeights j)

theorem right_partial_records_visits (prefixWeights outsideWeights : List ℤ) (j : ℕ) :
    (rightPartialRecords prefixWeights outsideWeights j).2 ≤
      (3*prefixWeights.length+5)*2^(prefixWeights.length+j+outsideWeights.length) := by
  let a : ℕ := 2^(prefixWeights.length+j)
  let b : ℕ := 2^outsideWeights.length
  have ha : 1≤a := Nat.one_le_pow _ _ (by decide)
  have hb : 1≤b := Nat.one_le_pow _ _ (by decide)
  have sa : (signedRecords prefixWeights j).2 ≤ 3*prefixWeights.length*a :=
    signed_records_visits prefixWeights j
  have sb : (binaryRecords outsideWeights).2 ≤ 3*b := by
    have h := binary_records_visits outsideWeights
    change (binaryRecords outsideWeights).2+3=3*b at h
    omega
  have rows := signed_records_length prefixWeights j
  change (signedRecords prefixWeights j).1.length ≤ a at rows
  simp only [rightPartialRecords]
  rw [(cross_visited_counts _ _ _).2,binary_records_length,pow_add]
  change (signedRecords prefixWeights j).2+(binaryRecords outsideWeights).2+
    2*((signedRecords prefixWeights j).1.length*b) ≤ (3*prefixWeights.length+5)*(a*b)
  have ab : (signedRecords prefixWeights j).1.length*b≤a*b := Nat.mul_le_mul_right _ rows
  have aa : a≤a*b := by simpa using Nat.mul_le_mul_left a hb
  have bb : b≤a*b := by simpa using Nat.mul_le_mul_right b ha
  calc
    _ ≤ (3*prefixWeights.length)*a+3*b+2*(a*b) := by omega
    _ ≤ (3*prefixWeights.length)*(a*b)+3*(a*b)+2*(a*b) := by
      exact Nat.add_le_add_right (Nat.add_le_add
        (Nat.mul_le_mul_left _ aa) (Nat.mul_le_mul_left _ bb)) _
    _ = _ := by ring

/-! Sparse buckets for the modular record-generation join. -/

inductive BucketTrie (α : Type)
  | vacant
  | leaf (rows : List α)
  | branch (left right : BucketTrie α)

private def BucketTrie.rows {α : Type} : BucketTrie α → List α
  | .leaf rows => rows
  | _ => []

private def BucketTrie.left {α : Type} : BucketTrie α → BucketTrie α
  | .branch left _ => left
  | _ => .vacant

private def BucketTrie.right {α : Type} : BucketTrie α → BucketTrie α
  | .branch _ right => right
  | _ => .vacant

private def insertBucket {α : Type} (key : ℕ) (row : α) :
    ℕ → BucketTrie α → BucketTrie α × ℕ
  | 0, tree => (.leaf (row :: tree.rows), 1)
  | depth+1, tree =>
    if key%2=0 then
      let result := insertBucket (key/2) row depth tree.left
      (.branch result.1 tree.right, result.2+1)
    else
      let result := insertBucket (key/2) row depth tree.right
      (.branch tree.left result.1, result.2+1)

private def readBucket {α : Type} (key : ℕ) :
    ℕ → BucketTrie α → List α × ℕ
  | 0, tree => (tree.rows, 1)
  | depth+1, tree =>
    let result := readBucket (key/2) depth (if key%2=0 then tree.left else tree.right)
    (result.1, result.2+1)

private theorem insert_bucket_visits {α : Type} (key : ℕ) (row : α)
    (depth : ℕ) (tree : BucketTrie α) :
    (insertBucket key row depth tree).2 = depth+1 := by
  induction depth generalizing key tree with
  | zero => rfl
  | succ depth ih =>
    simp only [insertBucket]
    split <;> simp [ih]

private theorem read_bucket_visits {α : Type} (key depth : ℕ) (tree : BucketTrie α) :
    (readBucket key depth tree).2 = depth+1 := by
  induction depth generalizing key tree with
  | zero => rfl
  | succ depth ih => simp [readBucket, ih]

private theorem read_insert_bucket {α : Type} (row : α) (depth key query : ℕ)
    (tree : BucketTrie α) (hk : key<2^depth) (hq : query<2^depth) :
    (readBucket query depth (insertBucket key row depth tree).1).1 =
      if key=query then row :: (readBucket query depth tree).1
      else (readBucket query depth tree).1 := by
  induction depth generalizing key query tree with
  | zero =>
    simp only [pow_zero] at hk hq
    have e : key=query := by omega
    simp [readBucket, insertBucket, BucketTrie.rows, e]
  | succ depth ih =>
    rw [pow_succ] at hk hq
    have hk' : key/2<2^depth := by omega
    have hq' : query/2<2^depth := by omega
    by_cases bk : key%2=0 <;> by_cases bq : query%2=0
    · have e : (key/2=query/2) = (key=query) := propext ⟨by omega, by omega⟩
      simp [insertBucket, readBucket, bk, bq, BucketTrie.left, ih _ _ _ hk' hq', e]
    · have e : key≠query := by omega
      simp [insertBucket, readBucket, bk, bq, BucketTrie.right, e]
    · have e : key≠query := by omega
      simp [insertBucket, readBucket, bk, bq, BucketTrie.left, e]
    · have e : (key/2=query/2) = (key=query) := propext ⟨by omega, by omega⟩
      simp [insertBucket, readBucket, bk, bq, BucketTrie.right, ih _ _ _ hk' hq', e]

private def buildBuckets {α : Type} (depth : ℕ) (key : α → ℕ) :
    List α → BucketTrie α × ℕ
  | [] => (.vacant,0)
  | row::rest =>
    let suffix := buildBuckets depth key rest
    let result := insertBucket (key row) row depth suffix.1
    (result.1, suffix.2+result.2)

private theorem build_bucket_visits {α : Type} (depth : ℕ) (key : α → ℕ) (rows : List α) :
    (buildBuckets depth key rows).2 = (depth+1)*rows.length := by
  induction rows with
  | nil => simp [buildBuckets]
  | cons row rows ih =>
    simp [buildBuckets, insert_bucket_visits, ih, Nat.mul_succ]

private theorem read_vacant_bucket {α : Type} (depth query : ℕ) :
    (readBucket query depth (BucketTrie.vacant : BucketTrie α)).1 = [] := by
  induction depth generalizing query with
  | zero => rfl
  | succ depth ih =>
    by_cases h : query%2=0 <;> simp [readBucket, h, BucketTrie.left, BucketTrie.right, ih]

private theorem read_built_bucket {α : Type} (depth : ℕ) (key : α → ℕ) (query : ℕ)
    (rows : List α) (hq : query<2^depth) (hk : ∀ row ∈ rows, key row<2^depth) :
    (readBucket query depth (buildBuckets depth key rows).1).1 =
      rows.filter (fun row => key row == query) := by
  induction rows with
  | nil => simp [buildBuckets, read_vacant_bucket]
  | cons row rows ih =>
    simp only [buildBuckets]
    rw [read_insert_bucket row depth _ _ _ (hk row (by simp)) hq]
    rw [ih (fun a ha => hk a (by simp [ha]))]
    by_cases h : key row=query <;> simp [h]

private def emitBuckets {α β : Type} (depth : ℕ) (tree : BucketTrie α) :
    List (β × Option ℕ) → List (β × α) × ℕ
  | [] => ([],0)
  | (payload, query)::rest =>
    let tail := emitBuckets depth tree rest
    match query with
    | none => (tail.1, tail.2+1)
    | some key =>
      let bucket := readBucket key depth tree
      let block := mapVisited (fun row => (payload,row)) bucket.1
      let output := appendVisited tail.1 block.1
      (output.1, 1+bucket.2+block.2+output.2+tail.2)

private theorem emit_bucket_rows {α β : Type} (depth : ℕ) (tree : BucketTrie α)
    (queries : List (β × Option ℕ)) :
    (emitBuckets depth tree queries).1 = queries.flatMap (fun (payload, query) =>
      match query with
      | none => []
      | some key => ((readBucket key depth tree).1).map (fun row => (payload,row))) := by
  induction queries with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨payload, _ | key⟩ <;>
      simp [emitBuckets, map_visited, append_visited, ih]

private theorem emit_bucket_visits {α β : Type} (depth : ℕ) (tree : BucketTrie α)
    (queries : List (β × Option ℕ)) :
    (emitBuckets depth tree queries).2 ≤
      (depth+2)*queries.length+2*(emitBuckets depth tree queries).1.length := by
  induction queries with
  | nil => simp [emitBuckets]
  | cons entry rest ih =>
    rcases entry with ⟨payload, _ | key⟩ <;>
      simp only [emitBuckets, map_visited, append_visited, read_bucket_visits,
        List.length_append, List.length_map, List.length_cons, Nat.mul_succ] <;> omega

private theorem cross_visited_rows {α β γ : Type} (f : α → β → γ)
    (as : List α) (bs : List β) :
    (crossVisited f bs as).1 = as.flatMap (fun a => bs.map (f a)) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [crossVisited, map_visited, append_visited, ih]

private def prepareBucketQueries {α β γ : Type} (f : α → β → γ) (bs : List β) :
    List α → List γ × ℕ
  | [] => ([],0)
  | a::as =>
    let block := mapVisited (f a) bs
    let tail := prepareBucketQueries f bs as
    let output := appendVisited tail.1 block.1
    (output.1,1+block.2+output.2+tail.2)

private theorem prepare_bucket_queries {α β γ : Type} (f : α → β → γ)
    (as : List α) (bs : List β) :
    prepareBucketQueries f bs as =
      (as.flatMap (fun a => bs.map (f a)), as.length+2*(as.length*bs.length)) := by
  induction as with
  | nil => simp [prepareBucketQueries]
  | cons a as ih =>
    simp only [prepareBucketQueries, ih, map_visited, append_visited, List.length_map,
      List.flatMap_cons, List.length_cons]
    congr 1
    ring

private def bucketKey (p rank residue : ℕ) : ℕ := rank*p+residue

private def residueQuery (p totalRank rank residue target : ℕ) : Option ℕ :=
  if rank≤totalRank then some (bucketKey p (totalRank-rank) ((target+p-residue)%p))
  else none

/-- Build a sparse index for the inner records, then emit the matching pairs in outer-row
and allowed-residue order. The counter charges each index node and each list-cell visit. -/
def residueBucketJoin {α β : Type} (depth p totalRank : ℕ)
    (outerRank outerResidue : β → ℕ) (innerRank innerResidue : α → ℕ)
    (outer : List β) (inner : List α) (allowed : List ℕ) : List (β × α) × ℕ :=
  let index := buildBuckets depth (fun row => bucketKey p (innerRank row) (innerResidue row)) inner
  let queries := prepareBucketQueries (fun row target =>
    (row, residueQuery p totalRank (outerRank row) (outerResidue row) target)) allowed outer
  let output := emitBuckets depth index.1 queries.1
  (output.1,index.2+queries.2+output.2)

/-- The cost bound is unconditional. Key-range hypotheses are needed only for correctness. -/
theorem residue_bucket_join_visits {α β : Type} (depth p totalRank : ℕ)
    (outerRank outerResidue : β → ℕ) (innerRank innerResidue : α → ℕ)
    (outer : List β) (inner : List α) (allowed : List ℕ) :
    let join := residueBucketJoin depth p totalRank outerRank outerResidue innerRank innerResidue
      outer inner allowed
    join.2 ≤ (depth+1)*inner.length+outer.length+
      (depth+4)*(outer.length*allowed.length)+2*join.1.length := by
  simp only [residueBucketJoin, build_bucket_visits, prepare_bucket_queries]
  have h := emit_bucket_visits depth
    (buildBuckets depth (fun row => bucketKey p (innerRank row) (innerResidue row)) inner).1
    (outer.flatMap (fun row => allowed.map (fun target =>
      (row, residueQuery p totalRank (outerRank row) (outerResidue row) target))))
  have hqueries : (outer.flatMap (fun row => allowed.map (fun target =>
      (row, residueQuery p totalRank (outerRank row) (outerResidue row) target)))).length =
        outer.length*allowed.length := by
    rw [← cross_visited_rows]
    exact (cross_visited_counts _ _ _).1
  rw [hqueries] at h
  rw [show (depth+4)*(outer.length*allowed.length) =
    2*(outer.length*allowed.length)+(depth+2)*(outer.length*allowed.length) by ring]
  omega

/-- Enough trie bits for every rank through the cap and every reduced residue. -/
def residueBucketDepth (p totalRank : ℕ) : ℕ := Nat.clog 2 ((totalRank+1)*p)

theorem residue_bucket_depth_le (p totalRank rankBits modulusBits : ℕ)
    (hr : totalRank+1≤2^rankBits) (hm : p≤2^modulusBits) :
    residueBucketDepth p totalRank≤rankBits+modulusBits := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  exact Nat.mul_le_mul hr hm

private theorem bucket_key_fits {p totalRank rank residue : ℕ}
    (hrank : rank≤totalRank) (hresidue : residue<p) :
    bucketKey p rank residue<2^residueBucketDepth p totalRank := by
  have hmul : (rank+1)*p≤(totalRank+1)*p := Nat.mul_le_mul_right _ (by omega)
  have hkey : bucketKey p rank residue<(rank+1)*p := by
    simp only [bucketKey, Nat.add_mul, Nat.one_mul]
    omega
  exact hkey.trans_le (hmul.trans (Nat.le_pow_clog (by decide) _))

private theorem bucket_key_eq {p a b x y : ℕ} (hx : x<p) (hy : y<p) :
    bucketKey p a x=bucketKey p b y ↔ a=b ∧ x=y := by
  constructor
  · intro he
    have hxy : x=y := by
      simpa only [bucketKey, Nat.mul_add_mod_of_lt hx, Nat.mul_add_mod_of_lt hy] using
        congrArg (· % p) he
    subst y
    have hp : 0<p := by omega
    have hm : a*p=b*p := by
      unfold bucketKey at he
      omega
    exact ⟨Nat.eq_of_mul_eq_mul_right hp hm,rfl⟩
  · rintro ⟨rfl,rfl⟩
    rfl

private theorem complementary_residue {p x y target : ℕ} (hx : x<p) (hy : y<p)
    (ht : target<p) : y=(target+p-x)%p ↔ (x+y)%p=target := by
  constructor
  · intro h
    rw [h, Nat.add_mod_mod, show x+(target+p-x)=target+p by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt ht]
  · intro h
    calc
      y = y%p := (Nat.mod_eq_of_lt hy).symm
      _ = ((x+y)+(p-x))%p := by
        rw [show x+y+(p-x)=y+p by omega, Nat.add_mod_right]
      _ = ((x+y)%p+(p-x))%p := (Nat.mod_add_mod (x+y) p (p-x)).symm
      _ = (target+p-x)%p := by rw [h, show target+(p-x)=target+p-x by omega]

/-- Exact list semantics, including multiplicities and stable order within each bucket.
Each outer/inner occurrence pair satisfying the rank and residue tests contributes once
for each occurrence of its (unique) resulting residue in the allowed list. -/
theorem residue_bucket_join_rows {α β : Type} (p totalRank : ℕ)
    (outerRank outerResidue : β → ℕ) (innerRank innerResidue : α → ℕ)
    (outer : List β) (inner : List α) (allowed : List ℕ)
    (hp : 0<p)
    (ho : ∀ row ∈ outer, outerResidue row<p)
    (hi : ∀ row ∈ inner, innerRank row≤totalRank ∧ innerResidue row<p)
    (ha : ∀ target ∈ allowed, target<p) :
    (residueBucketJoin (residueBucketDepth p totalRank) p totalRank
      outerRank outerResidue innerRank innerResidue outer inner allowed).1 =
      outer.flatMap (fun a => allowed.flatMap (fun target =>
        (inner.filter (fun b =>
          decide (outerRank a+innerRank b=totalRank ∧
            (outerResidue a+innerResidue b)%p=target))).map (fun b => (a,b)))) := by
  simp only [residueBucketJoin, emit_bucket_rows, prepare_bucket_queries, List.flatMap_assoc,
    List.flatMap_map]
  apply List.flatMap_congr
  intro a hamem
  apply List.flatMap_congr
  intro target htarget
  dsimp only
  by_cases hRank : outerRank a≤totalRank
  · simp only [residueQuery, if_pos hRank]
    rw [read_built_bucket _ _ _ _
      (bucket_key_fits (Nat.sub_le _ _) (Nat.mod_lt _ hp))
      (fun b hb => bucket_key_fits (hi b hb).1 (hi b hb).2)]
    congr 1
    apply List.filter_congr
    intro b hb
    rw [beq_eq_decide]
    congr 1
    rw [bucket_key_eq (hi b hb).2 (Nat.mod_lt _ hp),
      complementary_residue (ho a hamem) (hi b hb).2 (ha target htarget)]
    congr 1
    exact propext ⟨by omega,by omega⟩
  · simp only [residueQuery, if_neg hRank]
    have he : inner.filter (fun b => decide (outerRank a+innerRank b=totalRank ∧
        (outerResidue a+innerResidue b)%p=target)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro b _
      simp [show outerRank a+innerRank b≠totalRank by omega]
    rw [he]
    rfl

/-- Least nonnegative residue, including for signed prefix sums. -/
def integerResidue (p : ℕ) (value : ℤ) : ℕ := (value % (p:ℤ)).toNat

theorem integer_residue_lt {p : ℕ} (hp : 0<p) (value : ℤ) : integerResidue p value<p := by
  exact (Int.toNat_lt' hp).mpr (Int.emod_lt_of_pos value (by exact_mod_cast hp))

theorem integer_residue_add {p : ℕ} (hp : 0<p) (a b : ℤ) :
    integerResidue p (a+b)=(integerResidue p a+integerResidue p b)%p := by
  have hn : (p:ℤ)≠0 := by exact_mod_cast hp.ne'
  have hcast (a : ℤ) : (integerResidue p a:ℤ)=a%(p:ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hn)
  apply Int.ofNat_inj.mp
  push_cast
  rw [hcast, hcast, hcast, Int.add_emod]

/-- Count the occupied bits in the signed masks within the half-prefix width. -/
def signedMaskRank : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | width+1, plus, minus => plus%2+minus%2+signedMaskRank width (plus/2) (minus/2)

private theorem signed_mask_rank_zero (width : ℕ) : signedMaskRank width 0 0=0 := by
  induction width with
  | zero => rfl
  | succ width ih => simp [signedMaskRank, ih]

private theorem signed_mask_rank_head (width plus minus pbit mbit : ℕ)
    (hp : pbit<2) (hm : mbit<2) :
    signedMaskRank (width+1) (2*plus+pbit) (2*minus+mbit) =
      pbit+mbit+signedMaskRank width plus minus := by
  simp only [signedMaskRank,
    show (2*plus+pbit)%2=pbit by omega, show (2*minus+mbit)%2=mbit by omega,
    show (2*plus+pbit)/2=plus by omega, show (2*minus+mbit)/2=minus by omega]

theorem signed_records_rank_le (weights : List ℤ) (j : ℕ) (row : SignedRow)
    (hrow : row ∈ (signedRecords weights j).1) :
    signedMaskRank weights.length row.2.1 row.2.2≤j := by
  induction weights generalizing j row with
  | nil => simp [signedMaskRank]
  | cons x xs ih =>
    cases j with
    | zero =>
      have he : row=(0,0,0) := by simpa [signedRecords] using hrow
      simp [he, signed_mask_rank_zero]
    | succ j =>
      simp only [signedRecords, map_visited, append_visited, List.mem_append, List.mem_map] at hrow
      rcases hrow with hzero | (hplus | hminus)
      · obtain ⟨a,ha,rfl⟩ := hzero
        have h := ih (j+1) a ha
        rw [List.length_cons, signedHead, signed_mask_rank_head _ _ _ _ _ (by decide) (by decide)]
        omega
      · obtain ⟨a,ha,rfl⟩ := hplus
        have h := ih j a ha
        rw [List.length_cons, signedHead, signed_mask_rank_head _ _ _ _ _ (by decide) (by decide)]
        omega
      · obtain ⟨a,ha,rfl⟩ := hminus
        have h := ih j a ha
        rw [List.length_cons, signedHead, signed_mask_rank_head _ _ _ _ _ (by decide) (by decide)]
        omega

theorem right_partial_rank_le (prefixWeights outsideWeights : List ℤ) (j : ℕ)
    (row : RightRow) (hrow : row ∈ (rightPartialRecords prefixWeights outsideWeights j).1) :
    signedMaskRank prefixWeights.length row.2.1 row.2.2.1≤j := by
  simp only [rightPartialRecords, cross_visited_rows, List.mem_flatMap, List.mem_map] at hrow
  obtain ⟨signed, hs, _, _, rfl⟩ := hrow
  exact signed_records_rank_le prefixWeights j signed hs

/-- The modular left join, retaining both binary masks. -/
def binaryResidueBucketJoin (p : ℕ) (outer inner : List (ℤ × ℕ)) (allowed : List ℕ) :=
  residueBucketJoin (residueBucketDepth p 0) p 0 (fun _ => 0) (fun row => integerResidue p row.1)
    (fun _ => 0) (fun row => integerResidue p row.1) outer inner allowed

/-- The modular right join, retaining the signed and outside masks of both halves. -/
def signedResidueBucketJoin (p j outerWidth innerWidth : ℕ)
    (outer inner : List RightRow) (allowed : List ℕ) :=
  residueBucketJoin (residueBucketDepth p j) p j
    (fun row => signedMaskRank outerWidth row.2.1 row.2.2.1) (fun row => integerResidue p row.1)
    (fun row => signedMaskRank innerWidth row.2.1 row.2.2.1) (fun row => integerResidue p row.1)
    outer inner allowed

theorem binary_residue_bucket_join_rows (p : ℕ) (outer inner : List (ℤ × ℕ))
    (allowed : List ℕ) (hp : 0<p) (ha : ∀ r ∈ allowed, r<p) :
    (binaryResidueBucketJoin p outer inner allowed).1 = outer.flatMap (fun a =>
      allowed.flatMap (fun r =>
        (inner.filter (fun b => integerResidue p (a.1+b.1) == r)).map (fun b => (a,b)))) := by
  simpa [binaryResidueBucketJoin, integer_residue_add hp, beq_eq_decide] using
    residue_bucket_join_rows p 0 (fun _ => 0) (fun (a : ℤ × ℕ) => integerResidue p a.1)
      (fun _ => 0) (fun (b : ℤ × ℕ) => integerResidue p b.1) outer inner allowed hp
      (fun a _ => integer_residue_lt hp a.1)
      (fun b _ => ⟨Nat.le_refl 0, integer_residue_lt hp b.1⟩) ha

theorem signed_residue_bucket_join_rows (p j : ℕ)
    (outerPrefix outerOutside innerPrefix innerOutside : List ℤ)
    (allowed : List ℕ) (hp : 0<p) (ha : ∀ r ∈ allowed, r<p) :
    let outer := (rightPartialRecords outerPrefix outerOutside j).1
    let inner := (rightPartialRecords innerPrefix innerOutside j).1
    (signedResidueBucketJoin p j outerPrefix.length innerPrefix.length outer inner allowed).1 =
      outer.flatMap (fun a => allowed.flatMap (fun r => (inner.filter (fun b => decide
        (signedMaskRank outerPrefix.length a.2.1 a.2.2.1+
          signedMaskRank innerPrefix.length b.2.1 b.2.2.1=j ∧
        integerResidue p (a.1+b.1)=r))).map (fun b => (a,b)))) := by
  simpa [signedResidueBucketJoin, integer_residue_add hp] using
    residue_bucket_join_rows p j
      (fun (a : RightRow) => signedMaskRank outerPrefix.length a.2.1 a.2.2.1)
      (fun a => integerResidue p a.1)
      (fun (b : RightRow) => signedMaskRank innerPrefix.length b.2.1 b.2.2.1)
      (fun b => integerResidue p b.1)
      (rightPartialRecords outerPrefix outerOutside j).1
      (rightPartialRecords innerPrefix innerOutside j).1 allowed hp
      (fun a _ => integer_residue_lt hp a.1)
      (fun b hb => ⟨right_partial_rank_le innerPrefix innerOutside j b hb,
        integer_residue_lt hp b.1⟩) ha

/-- Both input lists share one partial-list volume. The output is charged separately. -/
theorem residue_bucket_join_stage {α β : Type} (depth p totalRank : ℕ)
    (outerRank outerResidue : β → ℕ) (innerRank innerResidue : α → ℕ)
    (outer : List β) (inner : List α) (allowed : List ℕ)
    (volume : ℝ) (ho : (outer.length:ℝ)≤volume) (hi : (inner.length:ℝ)≤volume) :
    let join := residueBucketJoin depth p totalRank outerRank outerResidue innerRank innerResidue
      outer inner allowed
    (join.2:ℝ) ≤ ((depth:ℝ)+2+((depth:ℝ)+4)*allowed.length)*volume+2*join.1.length := by
  let join := residueBucketJoin depth p totalRank outerRank outerResidue innerRank innerResidue
    outer inner allowed
  have hv := residue_bucket_join_visits depth p totalRank outerRank outerResidue
    innerRank innerResidue outer inner allowed
  change join.2 ≤ _ at hv
  have hc : (join.2:ℝ) ≤ ((depth:ℝ)+1)*inner.length+outer.length+
    ((depth:ℝ)+4)*(outer.length*allowed.length)+2*join.1.length := by exact_mod_cast hv
  calc
    _ ≤ ((depth:ℝ)+1)*inner.length+outer.length+
          ((depth:ℝ)+4)*(outer.length*allowed.length)+2*join.1.length := hc
    _ ≤ ((depth:ℝ)+1)*volume+volume+((depth:ℝ)+4)*(volume*allowed.length)+2*join.1.length := by
      gcongr
    _ = _ := by ring

/-- Row bound for either half of the binary left list. -/
theorem left_half_row_contract (weights : List ℤ) (m ℓ : ℕ)
    (h : weights.length≤(m+1)/2+(ℓ+1)/2) :
    ((binaryRecords weights).1.length:ℝ) ≤ (2:ℝ)^(((m:ℝ)+ℓ)/2+1) := by
  have hm := Nat.div_mul_le_self (m+1) 2
  have hℓ := Nat.div_mul_le_self (ℓ+1) 2
  have hw : 2*weights.length≤m+ℓ+2 := by omega
  have hw' : 2*(weights.length:ℝ)≤m+ℓ+2 := by exact_mod_cast hw
  rw [binary_records_length, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- Row bound for either half of the signed-prefix/right outside product. -/
theorem right_half_row_contract (prefixWeights outside : List ℤ) (m j k : ℕ)
    (hp : prefixWeights.length≤(m+1)/2) (ho : outside.length≤(k+1)/2) :
    ((rightPartialRecords prefixWeights outside j).1.length:ℝ) ≤
      (2:ℝ)^((m:ℝ)/2+j+(k:ℝ)/2+1) := by
  have hm := Nat.div_mul_le_self (m+1) 2
  have hk := Nat.div_mul_le_self (k+1) 2
  have hw : 2*(prefixWeights.length+outside.length)≤m+k+2 := by omega
  have hw' : 2*((prefixWeights.length:ℝ)+outside.length)≤m+k+2 := by exact_mod_cast hw
  have hrows : ((rightPartialRecords prefixWeights outside j).1.length:ℝ) ≤
      (2:ℝ)^(prefixWeights.length+j+outside.length : ℕ) := by
    exact_mod_cast right_partial_records_length prefixWeights outside j
  refine hrows.trans ?_
  rw [← Real.rpow_natCast]
  push_cast
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- The six existing stage volumes at the draft's exact integer parameters. -/
def draftStageVolume (n : ℕ) (i : Fin 6) : ℝ :=
  let m := prefixLength n
  let j := layerRadius m
  let ℓ := outsideLeft n m j
  (2:ℝ)^(stageLogVolumes n m j ℓ (log2 (m.choose j)) i)

private theorem draft_stage_volume_nonneg (n : ℕ) (i : Fin 6) :
    0≤draftStageVolume n i := by unfold draftStageVolume; positivity

/-- The bucket join adds index/probe charges at stages 3 and 4 and emitted-row charges
at stage 5. Other costs, including selection of the allowed rotation, retain their
original contracts. Obtain the two join hypotheses from residue_bucket_join_stage and
the half-list row contracts. -/
theorem draft_runtime_with_bucket_joins (n : ℕ) (hn : 17≤n)
    (baseCost : Fin 6 → ℝ) (baseOverhead probeOverhead keptOverhead : ℝ)
    (hb : 0≤baseOverhead) (hp : 0≤probeOverhead) (hk : 0≤keptOverhead)
    (contract : ∀ i, baseCost i≤baseOverhead*draftStageVolume n i)
    (leftVisits rightVisits leftKept rightKept : ℕ)
    (hl : (leftVisits:ℝ)≤probeOverhead*draftStageVolume n 3+2*leftKept)
    (hr : (rightVisits:ℝ)≤probeOverhead*draftStageVolume n 4+2*rightKept)
    (hkept : (leftKept:ℝ)+rightKept≤keptOverhead*draftStageVolume n 5) :
    (∑ i : Fin 6, baseCost i)+(leftVisits:ℝ)+rightVisits ≤
      6144*(baseOverhead+probeOverhead+2*keptOverhead)*
        ((prefixLength n:ℝ)+1)^2*(2:ℝ)^((432838/1000000:ℝ)*n) := by
  let extra : Fin 6 → ℝ := ![0,0,0,probeOverhead*draftStageVolume n 3,
    probeOverhead*draftStageVolume n 4,2*keptOverhead*draftStageVolume n 5]
  have he (i : Fin 6) :
      extra i≤(probeOverhead+2*keptOverhead)*draftStageVolume n i := by
    have hc : 0≤probeOverhead+2*keptOverhead := by positivity
    fin_cases i <;> simp [extra] <;>
      first
      | exact mul_nonneg hc (draft_stage_volume_nonneg n _)
      | exact mul_le_mul_of_nonneg_right (by linarith) (draft_stage_volume_nonneg n _)
  have hc (i : Fin 6) :
      baseCost i+extra i≤(baseOverhead+probeOverhead+2*keptOverhead)*draftStageVolume n i := by
    calc
      _ ≤ baseOverhead*draftStageVolume n i+
          (probeOverhead+2*keptOverhead)*draftStageVolume n i := add_le_add (contract i) (he i)
      _ = _ := by ring
  have hsum : (leftVisits:ℝ)+rightVisits≤∑ i : Fin 6, extra i := by
    simp [Fin.sum_univ_succ, extra]
    linarith
  calc
    _ ≤ (∑ i : Fin 6, baseCost i)+(∑ i : Fin 6, extra i) := by linarith
    _ = ∑ i : Fin 6, (baseCost i+extra i) := (Finset.sum_add_distrib).symm
    _ ≤ _ := draft_runtime_envelope n hn _ (by positivity) _ hc

/-- Assemble the preceding contracts for the two executable joins. The only row
budgets supplied by the caller are the partial-list volumes and the kept-row volume. -/
private theorem bucket_runtime_of_kept_rows (n p outerWidth innerWidth : ℕ) (hn : 17≤n)
    (leftOuter leftInner : List (ℤ × ℕ)) (rightOuter rightInner : List RightRow)
    (leftAllowed rightAllowed : List ℕ)
    (baseCost : Fin 6 → ℝ) (baseOverhead keptOverhead : ℝ)
    (hb : 0≤baseOverhead) (hk : 0≤keptOverhead)
    (contract : ∀ i, baseCost i≤baseOverhead*draftStageVolume n i)
    (hlo : (leftOuter.length:ℝ)≤draftStageVolume n 3)
    (hli : (leftInner.length:ℝ)≤draftStageVolume n 3)
    (hro : (rightOuter.length:ℝ)≤draftStageVolume n 4)
    (hri : (rightInner.length:ℝ)≤draftStageVolume n 4) :
    let j := layerRadius (prefixLength n)
    let left := binaryResidueBucketJoin p leftOuter leftInner leftAllowed
    let right := signedResidueBucketJoin p j outerWidth innerWidth rightOuter rightInner rightAllowed
    let dL : ℝ := residueBucketDepth p 0
    let dR : ℝ := residueBucketDepth p j
    let leftFactor := dL+2+(dL+4)*leftAllowed.length
    let rightFactor := dR+2+(dR+4)*rightAllowed.length
    (left.1.length:ℝ)+right.1.length≤keptOverhead*draftStageVolume n 5 →
      (∑ i : Fin 6, baseCost i)+(left.2:ℝ)+right.2 ≤
        6144*(baseOverhead+max leftFactor rightFactor+2*keptOverhead)*
          ((prefixLength n:ℝ)+1)^2*(2:ℝ)^((432838/1000000:ℝ)*n) := by
  dsimp only
  intro hkept
  have hl := residue_bucket_join_stage (residueBucketDepth p 0) p 0
    (fun _ => 0) (fun (a : ℤ × ℕ) => integerResidue p a.1)
    (fun _ => 0) (fun (b : ℤ × ℕ) => integerResidue p b.1)
    leftOuter leftInner leftAllowed (draftStageVolume n 3) hlo hli
  have hr := residue_bucket_join_stage (residueBucketDepth p (layerRadius (prefixLength n))) p
    (layerRadius (prefixLength n))
    (fun (a : RightRow) => signedMaskRank outerWidth a.2.1 a.2.2.1)
    (fun a => integerResidue p a.1)
    (fun (b : RightRow) => signedMaskRank innerWidth b.2.1 b.2.2.1)
    (fun b => integerResidue p b.1)
    rightOuter rightInner rightAllowed (draftStageVolume n 4) hro hri
  refine draft_runtime_with_bucket_joins n hn baseCost baseOverhead _ keptOverhead hb
    (le_trans (by positivity) (le_max_left _ _)) hk contract _ _ _ _ ?_ ?_ hkept
  · exact hl.trans (add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (draft_stage_volume_nonneg n 3)) le_rfl)
  · exact hr.trans (add_le_add
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (draft_stage_volume_nonneg n 4)) le_rfl)

section Rotation

variable {p : ℕ} [NeZero p]

/-- The sum of exact histogram prices on a rotated cover. -/
def rotationScore (price : Fin p → ℕ) (cover : List (Fin p)) (shift : Fin p) : ℕ :=
  (cover.map (fun r => price (r+shift))).sum

private def scoreVisited (price : Fin p → ℕ) (shift : Fin p) :
    List (Fin p) → ℕ × ℕ
  | [] => (0,0)
  | r::rest =>
    let tail := scoreVisited price shift rest
    (price (r+shift)+tail.1,tail.2+1)

omit [NeZero p] in
private theorem score_visited (price : Fin p → ℕ) (shift : Fin p) (cover : List (Fin p)) :
    scoreVisited price shift cover=(rotationScore price cover shift,cover.length) := by
  induction cover with
  | nil => rfl
  | cons r rest ih => simp [scoreVisited, ih, rotationScore]

private def scanRotations (price : Fin p → ℕ) (cover : List (Fin p)) :
    (Fin p × ℕ) → List (Fin p) → (Fin p × ℕ) × ℕ
  | best, [] => (best,0)
  | best, shift :: rest =>
    let score := scoreVisited price shift cover
    let tail := scanRotations price cover (if score.1<best.2 then (shift,score.1) else best) rest
    (tail.1,tail.2+score.2+1)

/-- Scan shifts in ascending order. Ties retain the first shift. The counter charges one
candidate step and one histogram access per cover residue, including the initial score. -/
def selectRotation (price : Fin p → ℕ) (cover : List (Fin p)) : (Fin p × ℕ) × ℕ :=
  let initial := scoreVisited price 0 cover
  let best := scanRotations price cover (0,initial.1) (List.finRange p)
  (best.1,best.2+initial.2+1)

omit [NeZero p] in
private theorem scan_rotations_spec (price : Fin p → ℕ) (cover : List (Fin p))
    (shifts : List (Fin p)) (best : Fin p × ℕ)
    (hb : best.2=rotationScore price cover best.1) :
    let chosen := (scanRotations price cover best shifts).1
    chosen.2=rotationScore price cover chosen.1 ∧ chosen.2≤best.2 ∧
      ∀ shift ∈ shifts, chosen.2≤rotationScore price cover shift := by
  induction shifts generalizing best with
  | nil => simp [scanRotations, hb]
  | cons shift rest ih =>
    by_cases h : rotationScore price cover shift<best.2
    · rw [scanRotations, score_visited, if_pos h]
      obtain ⟨he,hle,hr⟩ := ih (shift,rotationScore price cover shift) rfl
      exact ⟨he, hle.trans h.le, fun s hs => (List.mem_cons.mp hs).elim
        (fun e => e ▸ hle) (hr s)⟩
    · rw [scanRotations, score_visited, if_neg h]
      obtain ⟨he,hle,hr⟩ := ih best hb
      have hnot : best.2≤rotationScore price cover shift := Nat.le_of_not_gt h
      refine ⟨he,hle,?_⟩
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact hle.trans hnot
      · exact hr s hs

omit [NeZero p] in
private theorem scan_rotations_visits (price : Fin p → ℕ) (cover : List (Fin p))
    (shifts : List (Fin p)) (best : Fin p × ℕ) :
    (scanRotations price cover best shifts).2=shifts.length*(cover.length+1) := by
  induction shifts generalizing best with
  | nil => simp [scanRotations]
  | cons s rest ih =>
    simp only [scanRotations, score_visited, ih, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem select_rotation_spec (price : Fin p → ℕ) (cover : List (Fin p)) :
    let result := selectRotation price cover
    result.1.2=rotationScore price cover result.1.1 ∧
      (∀ shift, result.1.2≤rotationScore price cover shift) ∧
      result.2=(p+1)*(cover.length+1) := by
  have h := scan_rotations_spec price cover (List.finRange p)
    (0,rotationScore price cover 0) rfl
  simp only [selectRotation, score_visited]
  refine ⟨h.1,fun s => h.2.2 s (List.mem_finRange s),?_⟩
  rw [scan_rotations_visits, List.length_finRange, Nat.add_mul, Nat.one_mul]
  omega

private theorem sum_rotation_scores (price : Fin p → ℕ) (cover : List (Fin p)) :
    (∑ s : Fin p, rotationScore price cover s)=cover.length*(∑ r : Fin p, price r) := by
  induction cover with
  | nil => simp [rotationScore]
  | cons r cover ih =>
    change (∑ s : Fin p, (price (r+s)+rotationScore price cover s)) =
      (cover.length+1)*(∑ s : Fin p, price s)
    have hr : (∑ s : Fin p, price (r+s))=∑ s : Fin p, price s :=
      Equiv.sum_comp (Equiv.addLeft r) price
    rw [Finset.sum_add_distrib, ih, hr, Nat.add_mul]
    omega

theorem select_rotation_le_average (price : Fin p → ℕ) (cover : List (Fin p)) :
    p*(selectRotation price cover).1.2 ≤ cover.length*(∑ r : Fin p, price r) := by
  rw [← sum_rotation_scores]
  calc
    _ = ∑ _ : Fin p, (selectRotation price cover).1.2 := by simp
    _ ≤ _ := Finset.sum_le_sum (fun s _ => (select_rotation_spec price cover).2.1 s)

private def finiteResidue (value : ℤ) : Fin p :=
  ⟨integerResidue p value, integer_residue_lt (NeZero.pos p) value⟩

/-- Residues of the unfiltered, rank-compatible pairs. This list is a specification for
the histogram. A histogram backend can produce the same counts using convolution. -/
def pairResidues {α β : Type} (leftKey : β → ℤ) (rightKey : α → ℤ)
    (eligible : β → α → Bool) (outer : List β) (inner : List α) : List (Fin p) :=
  outer.flatMap (fun a => (inner.filter (eligible a)).map (fun b =>
    finiteResidue (leftKey a+rightKey b)))

private theorem sum_map_add_nat {α : Type} (xs : List α) (f g : α → ℕ) :
    (xs.map fun a => f a+g a).sum=(xs.map f).sum+(xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [ih]; omega

private theorem count_pair_residues {α β : Type} (leftKey : β → ℤ) (rightKey : α → ℤ)
    (eligible : β → α → Bool) (outer : List β) (inner : List α) (r : Fin p) :
    (pairResidues leftKey rightKey eligible outer inner).count r =
      (outer.map (fun a => (inner.filter (fun b => eligible a b &&
        (integerResidue p (leftKey a+rightKey b) == r.val))).length)).sum := by
  have local_count (a : β) :
      ((inner.filter (eligible a)).map (fun b =>
        (finiteResidue (p := p) (leftKey a+rightKey b)))).count r =
      (inner.filter (fun b => eligible a b &&
        (integerResidue p (leftKey a+rightKey b) == r.val))).length := by
    rw [List.count_eq_length_filter, List.filter_map, List.length_map, List.filter_filter]
    apply congrArg List.length
    apply List.filter_congr
    intro b _
    simp [finiteResidue, beq_eq_decide, Fin.ext_iff, Bool.and_comm]
  induction outer with
  | nil => rfl
  | cons a as ih =>
    simp only [pairResidues, List.flatMap_cons, List.count_append, List.map_cons, List.sum_cons]
    rw [local_count, ← ih]
    rfl

private theorem grouped_pair_count {α β : Type} (leftKey : β → ℤ) (rightKey : α → ℤ)
    (eligible : β → α → Bool) (outer : List β) (inner : List α) (allowed : List (Fin p)) :
    (outer.flatMap (fun a => allowed.flatMap (fun r =>
      (inner.filter (fun b => eligible a b &&
        (integerResidue p (leftKey a+rightKey b) == r.val))).map (fun b => (a,b))))).length =
      (allowed.map fun r => (pairResidues leftKey rightKey eligible outer inner).count r).sum := by
  induction outer with
  | nil =>
    simp only [pairResidues, List.flatMap_nil, List.length_nil, List.count_nil]
    induction allowed with
    | nil => rfl
    | cons r rs ih => simp
  | cons a as ih =>
    have hpair : pairResidues (p := p) leftKey rightKey eligible (a::as) inner =
        pairResidues leftKey rightKey eligible [a] inner++
          pairResidues leftKey rightKey eligible as inner := by
      simp [pairResidues]
    rw [hpair]
    simp only [List.flatMap_cons, List.length_append, List.count_append, sum_map_add_nat]
    rw [← ih]
    congr 1
    simp only [List.length_flatMap, List.length_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro r _
    simpa using (count_pair_residues leftKey rightKey eligible [a] inner r).symm

omit [NeZero p] in
private theorem sum_counts (xs : List (Fin p)) : (∑ r : Fin p, xs.count r)=xs.length := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.count_cons, List.length_cons, beq_iff_eq]
    rw [Finset.sum_add_distrib, ih]
    simp

/-- Right keys use the complement of the same rotated left residue. -/
def combinedPrice (target : Fin p) (left right : List (Fin p)) (r : Fin p) : ℕ :=
  left.count r+right.count (target-r)

theorem sum_combined_price (target : Fin p) (left right : List (Fin p)) :
    (∑ r : Fin p, combinedPrice target left right r)=left.length+right.length := by
  simp only [combinedPrice, Finset.sum_add_distrib, sum_counts]
  rw [show (∑ r : Fin p, right.count (target-r))=∑ r : Fin p, right.count r by
    simpa [sub_eq_add_neg] using
      Equiv.sum_comp ((Equiv.neg (Fin p)).trans (Equiv.addLeft target)) right.count]
  rw [sum_counts]

end Rotation

private def signedRank (width : ℕ) (r : SignedRow) : ℕ :=
  signedMaskRank width r.2.1 r.2.2

private def rightRank (width : ℕ) (r : RightRow) : ℕ :=
  signedMaskRank width r.2.1 r.2.2.1

private theorem signed_head_rank (width : ℕ) (value : ℤ) (a b : ℕ) (row : SignedRow)
    (ha : a<2) (hb : b<2) :
    signedRank (width+1) (signedHead value a b row)=a+b+signedRank width row := by
  exact signed_mask_rank_head width _ _ _ _ ha hb

private theorem signed_records_rank_count (weights : List ℤ) (cap k : ℕ) (hk : k≤cap) :
    (signedRecords weights cap).1.countP (fun a => signedRank weights.length a == k) =
      weights.length.choose k*2^k := by
  induction weights generalizing cap k with
  | nil =>
    cases k <;> simp [signedRecords, signedRank, signedMaskRank]
  | cons x xs ih =>
    cases cap with
    | zero =>
      have e : k=0 := Nat.eq_zero_of_le_zero hk
      subst k
      simp [signedRecords, signedRank, signed_mask_rank_zero]
    | succ cap =>
      have h₀ (r : SignedRow) :
          signedRank (xs.length+1) (signedHead 0 0 0 r)=signedRank xs.length r := by
        simpa using signed_head_rank xs.length 0 0 0 r (by decide) (by decide)
      have h₁ (r : SignedRow) :
          signedRank (xs.length+1) (signedHead x 1 0 r)=signedRank xs.length r+1 := by
        simpa [Nat.add_comm] using signed_head_rank xs.length x 1 0 r (by decide) (by decide)
      have h₂ (r : SignedRow) :
          signedRank (xs.length+1) (signedHead (-x) 0 1 r)=signedRank xs.length r+1 := by
        simpa [Nat.add_comm] using signed_head_rank xs.length (-x) 0 1 r (by decide) (by decide)
      simp only [signedRecords, map_visited, append_visited, List.countP_append,
        List.countP_map, Function.comp_def, List.length_cons, h₀, h₁, h₂]
      cases k with
      | zero => simp [ih (cap+1) 0 (by omega)]
      | succ k =>
        simp only [beq_eq_decide, Nat.add_right_cancel_iff] at ih ⊢
        rw [ih (cap+1) (k+1) hk, ih cap k (by omega)]
        rw [Nat.choose_succ_succ, pow_succ]
        ring

private theorem count_flatMap_const {α β : Type} (xs : List α) (ys : List β)
    (f : α → β → Bool) (g : α → Bool) (h : ∀ a b, f a b=g a) :
    (xs.map (fun a => (ys.countP (f a)))).sum=xs.countP g*ys.length := by
  have hcount (a : α) : ys.countP (f a)=(if g a then ys.length else 0) := by
    simp only [show f a = fun _ => g a from funext (h a)]
    cases hg : g a <;> simp
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, hcount a, ih, List.countP_cons]
    cases g a <;> simp [Nat.add_mul, Nat.add_comm]

private theorem right_partial_rank_count (prefixWeights outside : List ℤ) (cap k : ℕ)
    (hk : k≤cap) :
    (rightPartialRecords prefixWeights outside cap).1.countP
      (fun a => rightRank prefixWeights.length a == k) =
        prefixWeights.length.choose k*2^k*2^outside.length := by
  simp only [rightPartialRecords, cross_visited_rows, List.countP_flatMap, List.countP_map,
    Function.comp_def]
  calc
    _ = (signedRecords prefixWeights cap).1.countP (fun row => signedRank prefixWeights.length row == k) *
          (binaryRecords outside).1.length :=
        count_flatMap_const _ _ (fun a _ => signedRank prefixWeights.length a == k) _ (fun _ _ => rfl)
    _ = _ := by rw [signed_records_rank_count _ _ _ hk, binary_records_length]

private theorem rank_pair_count {α β : Type} (aRank : β → ℕ) (bRank : α → ℕ)
    (outer : List β) (inner : List α) (j : ℕ) :
    (outer.map (fun a => inner.countP (fun b => aRank a+bRank b == j))).sum =
      ∑ i ∈ Finset.range (j+1),
        outer.countP (fun a => aRank a == i)*inner.countP (fun b => bRank b == j-i) := by
  have head_count (a : β) :
      inner.countP (fun b => aRank a+bRank b == j) =
        ∑ i ∈ Finset.range (j+1),
          if aRank a=i then inner.countP (fun b => bRank b == j-i) else 0 := by
    classical
    simp only [Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]
    by_cases h : aRank a≤j
    · rw [if_pos h]
      apply List.countP_congr
      intro b _
      simp only [beq_iff_eq]
      omega
    · rw [if_neg h]
      apply List.countP_eq_zero.mpr
      intro b _
      simp only [beq_iff_eq]
      omega
  induction outer with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, Nat.add_mul,
      Finset.sum_add_distrib, ih]
    rw [head_count a]
    rw [Nat.add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : aRank a=i <;> simp [h]

section JoinedRotation

variable {p : ℕ} [NeZero p]

/-- Raw left pair residues before filtering. This is a specification list. -/
def leftPairResidues (outer inner : List (ℤ × ℕ)) : List (Fin p) :=
  pairResidues Prod.fst Prod.fst (fun _ _ => true) outer inner

/-- Raw right pair residues after enforcing the total signed rank. -/
def rightPairResidues (j outerWidth innerWidth : ℕ) (outer inner : List RightRow) : List (Fin p) :=
  pairResidues Prod.fst Prod.fst (fun a b => rightRank outerWidth a+rightRank innerWidth b == j)
    outer inner

theorem left_pair_volume (outer inner : List ℤ) :
    (leftPairResidues (p := p) (binaryRecords outer).1 (binaryRecords inner).1).length =
      2^(outer.length+inner.length) := by
  simp only [leftPairResidues, pairResidues, List.filter_true, List.length_flatMap, List.length_map,
    List.map_const', List.sum_replicate_nat, binary_records_length, pow_add]

theorem right_pair_volume (outerPrefix outerOutside innerPrefix innerOutside : List ℤ) (j : ℕ) :
    (rightPairResidues (p := p) j outerPrefix.length innerPrefix.length
      (rightPartialRecords outerPrefix outerOutside j).1
      (rightPartialRecords innerPrefix innerOutside j).1).length =
      (outerPrefix.length+innerPrefix.length).choose j*2^j*
        2^(outerOutside.length+innerOutside.length) := by
  simp only [rightPairResidues, pairResidues, List.length_flatMap, List.length_map,
    ← List.countP_eq_length_filter]
  rw [rank_pair_count, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hir : i≤j := by simpa using hi
  rw [right_partial_rank_count _ _ _ _ hir,
    right_partial_rank_count _ _ _ _ (Nat.sub_le _ _), pow_add]
  have he : (2:ℕ)^i*2^(j-i)=2^j := by rw [← pow_add, Nat.add_sub_of_le hir]
  rw [← he]
  ring

theorem binary_join_count (outer inner : List (ℤ × ℕ)) (allowed : List (Fin p)) :
    (binaryResidueBucketJoin p outer inner (allowed.map Fin.val)).1.length =
      (allowed.map fun r => (leftPairResidues outer inner).count r).sum := by
  have hallowed : ∀ r ∈ allowed.map Fin.val, r<p := by
    intro r hr
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr
    exact s.isLt
  rw [binary_residue_bucket_join_rows p outer inner _ (NeZero.pos p) hallowed]
  simpa [leftPairResidues, List.flatMap_map] using
    grouped_pair_count Prod.fst Prod.fst (fun _ _ => true) outer inner allowed

theorem signed_join_count (outerPrefix outerOutside innerPrefix innerOutside : List ℤ) (j : ℕ)
    (allowed : List (Fin p)) :
    let outer := (rightPartialRecords outerPrefix outerOutside j).1
    let inner := (rightPartialRecords innerPrefix innerOutside j).1
    (signedResidueBucketJoin p j outerPrefix.length innerPrefix.length
      outer inner (allowed.map Fin.val)).1.length =
      (allowed.map fun r => (rightPairResidues j outerPrefix.length innerPrefix.length outer inner).count r).sum := by
  have hallowed : ∀ r ∈ allowed.map Fin.val, r<p := by
    intro r hr
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr
    exact s.isLt
  dsimp only
  rw [signed_residue_bucket_join_rows p j outerPrefix outerOutside innerPrefix innerOutside _
    (NeZero.pos p) hallowed]
  simpa [rightPairResidues, rightRank, List.flatMap_map, beq_eq_decide, Bool.decide_and] using
    grouped_pair_count Prod.fst Prod.fst
      (fun a b => rightRank outerPrefix.length a+rightRank innerPrefix.length b == j)
      (rightPartialRecords outerPrefix outerOutside j).1
      (rightPartialRecords innerPrefix innerOutside j).1 allowed

end JoinedRotation

/-- The two binary halves and the two signed-prefix/outside halves used by the joins. -/
structure BucketSplit where
  leftOuter : List ℤ
  leftInner : List ℤ
  outerPrefix : List ℤ
  outerOutside : List ℤ
  innerPrefix : List ℤ
  innerOutside : List ℤ

section RotationRuntime

variable {p : ℕ} [NeZero p]

private def rawLeft (split : BucketSplit) : List (Fin p) :=
  leftPairResidues (binaryRecords split.leftOuter).1 (binaryRecords split.leftInner).1

private def rawRight (split : BucketSplit) (j : ℕ) : List (Fin p) :=
  rightPairResidues j split.outerPrefix.length split.innerPrefix.length
    (rightPartialRecords split.outerPrefix split.outerOutside j).1
    (rightPartialRecords split.innerPrefix split.innerOutside j).1

/-- The contract for a histogram backend. The runtime uses a lookup function supplied
by the backend. The raw pair lists here only specify the required counts. -/
def bucketHistogramSpec (split : BucketSplit) (j : ℕ) (target : Fin p) : Fin p → ℕ :=
  combinedPrice target (rawLeft split) (rawRight split j)

structure RotatedBucketResult (p : ℕ) where
  shift : Fin p
  rotationVisits : ℕ
  left : List ((ℤ × ℕ) × (ℤ × ℕ)) × ℕ
  right : List (RightRow × RightRow) × ℕ

/-- Perform one rotation scan and run the two bucket joins using its retained residues. -/
def rotatedBucketJoins (split : BucketSplit) (j : ℕ) (target : Fin p)
    (price : Fin p → ℕ) (cover : List (Fin p)) : RotatedBucketResult p :=
  let selected := selectRotation price cover
  let allowed := cover.map (fun r => r+selected.1.1)
  let left := binaryResidueBucketJoin p (binaryRecords split.leftOuter).1
    (binaryRecords split.leftInner).1 (allowed.map Fin.val)
  let right := signedResidueBucketJoin p j split.outerPrefix.length split.innerPrefix.length
    (rightPartialRecords split.outerPrefix split.outerOutside j).1
    (rightPartialRecords split.innerPrefix split.innerOutside j).1
    (allowed.map (fun r => (target-r).val))
  ⟨selected.1.1, selected.2, left, right⟩

theorem rotated_bucket_row_count (split : BucketSplit) (j : ℕ) (target : Fin p)
    (price : Fin p → ℕ) (cover : List (Fin p))
    (hprice : ∀ r, price r=bucketHistogramSpec split j target r) :
    let result := rotatedBucketJoins split j target price cover
    result.left.1.length+result.right.1.length=(selectRotation price cover).1.2 := by
  let shift := (selectRotation price cover).1.1
  let allowed := cover.map (· + shift)
  have hl := binary_join_count (binaryRecords split.leftOuter).1 (binaryRecords split.leftInner).1 allowed
  have hr := signed_join_count split.outerPrefix split.outerOutside split.innerPrefix split.innerOutside
    j (allowed.map (target - ·))
  simp only [List.map_map, Function.comp_def] at hr
  change (binaryResidueBucketJoin p _ _ (allowed.map Fin.val)).1.length+
      (signedResidueBucketJoin p j _ _ _ _ (allowed.map (fun r => (target-r).val))).1.length=_
  rw [hl, hr, (select_rotation_spec price cover).1]
  simp only [allowed, List.map_map, Function.comp_def]
  change (cover.map (fun r => (rawLeft split).count (r+shift))).sum+
    (cover.map (fun r => (rawRight split j).count (target-(r+shift)))).sum=_
  simp only [rotationScore, hprice, bucketHistogramSpec, combinedPrice, sum_map_add_nat]
  rfl

theorem rotated_bucket_rows_le_average (split : BucketSplit) (j : ℕ) (target : Fin p)
    (price : Fin p → ℕ) (cover : List (Fin p))
    (hprice : ∀ r, price r=bucketHistogramSpec split j target r) :
    let result := rotatedBucketJoins split j target price cover
    p*(result.left.1.length+result.right.1.length)≤
      cover.length*(2^(split.leftOuter.length+split.leftInner.length)+
        (split.outerPrefix.length+split.innerPrefix.length).choose j*2^j*
          2^(split.outerOutside.length+split.innerOutside.length)) := by
  dsimp only
  rw [rotated_bucket_row_count split j target price cover hprice]
  have h := select_rotation_le_average price cover
  simp only [hprice, bucketHistogramSpec, sum_combined_price] at h
  unfold rawLeft rawRight at h
  rwa [left_pair_volume, right_pair_volume] at h

end RotationRuntime

private theorem draft_choose_pos (n : ℕ) :
    0<(prefixLength n).choose (layerRadius (prefixLength n)) := by
  apply Nat.choose_pos
  unfold layerRadius
  omega

private theorem draft_kept_row_budget (n p r outside kept : ℕ) (hn : 17≤n)
    (hsplit : let m := prefixLength n; let j := layerRadius m
      m+outsideLeft n m j+outside=n)
    (hmodulus : (prefixLength n).choose (layerRadius (prefixLength n))≤2*p)
    (hpairs : let m := prefixLength n; let j := layerRadius m
      p*kept≤r*(2^(m+outsideLeft n m j)+(m.choose j)*2^j*2^outside)) :
    (kept:ℝ)≤2*r*draftStageVolume n 5 := by
  let m := prefixLength n
  let j := layerRadius m
  let ℓ := outsideLeft n m j
  let K := m.choose j
  let h := log2 K
  let mid : ℝ := ((n:ℝ)+h+j)/2
  have hK : (0:ℝ)<K := by exact_mod_cast draft_choose_pos n
  have htwo : (0:ℝ)<2 := by norm_num
  have hlog : (2:ℝ)^h=K := two_rpow_log2 hK
  have hV : draftStageVolume n 5=(2:ℝ)^(((n:ℝ)+j-h)/2+2) := rfl
  obtain ⟨_,_,_, hlo,hhi⟩ := draft_parameters_rounding n hn
  change ((n:ℝ)-2*m+h+j)/2-1≤ℓ at hlo
  change (ℓ:ℝ)≤((n:ℝ)-2*m+h+j)/2 at hhi
  change m+ℓ+outside=n at hsplit
  have hs : (m:ℝ)+ℓ+outside=n := by exact_mod_cast hsplit
  have hL : (2:ℝ)^(m+ℓ : ℕ) ≤ (2:ℝ)^(mid+1) := by
    rw [← Real.rpow_natCast]
    push_cast
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    dsimp [mid]
    linarith
  have hR : (K:ℝ)*(2:ℝ)^j*(2:ℝ)^outside ≤ (2:ℝ)^(mid+1) := by
    rw [← hlog, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_add htwo, ← Real.rpow_add htwo]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    dsimp [mid]
    linarith
  have hmass : (2:ℝ)^(m+ℓ : ℕ)+K*(2:ℝ)^j*(2:ℝ)^outside ≤ K*draftStageVolume n 5 := by
    have he : (K:ℝ)*draftStageVolume n 5=(2:ℝ)^(mid+1)*2 := by
      rw [hV, ← hlog, ← Real.rpow_add htwo,
        show h+(((n:ℝ)+j-h)/2+2)=mid+1+1 by dsimp [mid]; ring,
        Real.rpow_add htwo, Real.rpow_one]
    rw [he]
    linarith
  have hm : (K:ℝ)≤2*p := by exact_mod_cast hmodulus
  change p*kept≤r*(2^(m+ℓ)+K*2^j*2^outside) at hpairs
  have hp : (p:ℝ)*kept≤r*((2:ℝ)^(m+ℓ : ℕ)+K*(2:ℝ)^j*(2:ℝ)^outside) := by
    exact_mod_cast hpairs
  apply (mul_le_mul_iff_of_pos_left hK).mp
  calc
    (K:ℝ)*kept ≤ (2*p)*kept := mul_le_mul_of_nonneg_right hm (by positivity)
    _ = 2*((p:ℝ)*kept) := by ring
    _ ≤ 2*(r*(K*draftStageVolume n 5)) :=
      mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_left hmass (by positivity)))
        (by norm_num)
    _ = _ := by ring

/-- The kept-row contract for the actual joins, discharged by the selected rotation. -/
theorem rotated_bucket_kept_row_budget {p : ℕ} [NeZero p] (n : ℕ) (hn : 17≤n)
    (split : BucketSplit) (target : Fin p) (price : Fin p → ℕ) (cover : List (Fin p)) :
    let m := prefixLength n
    let j := layerRadius m
    let ℓ := outsideLeft n m j
    let result := rotatedBucketJoins split j target price cover
    (∀ r, price r=bucketHistogramSpec split j target r) →
    m.choose j≤2*p →
    split.leftOuter.length+split.leftInner.length=m+ℓ →
    split.outerPrefix.length+split.innerPrefix.length=m →
    m+ℓ+(split.outerOutside.length+split.innerOutside.length)=n →
    (result.left.1.length:ℝ)+result.right.1.length≤2*cover.length*draftStageVolume n 5 := by
  dsimp only
  intro hprice hlow hleft hprefix houtside
  let j := layerRadius (prefixLength n)
  let result := rotatedBucketJoins split j target price cover
  have havg := rotated_bucket_rows_le_average split j target price cover hprice
  dsimp only at havg
  rw [hleft, hprefix] at havg
  have hrows := draft_kept_row_budget n p cover.length
    (split.outerOutside.length+split.innerOutside.length)
    (result.left.1.length+result.right.1.length) hn houtside hlow havg
  exact_mod_cast hrows

private theorem rotation_visits_stage {p : ℕ} [NeZero p] (n primeFactor : ℕ)
    (price : Fin p → ℕ) (cover : List (Fin p))
    (hp : p≤primeFactor*(prefixLength n).choose (layerRadius (prefixLength n))) :
    ((selectRotation price cover).2:ℝ)≤
      ((primeFactor:ℝ)+1)*(cover.length+1)*draftStageVolume n 2 := by
  let m := prefixLength n
  let K := m.choose (layerRadius m)
  have hK : (0:ℝ)<K := by exact_mod_cast draft_choose_pos n
  have hv : (K:ℝ)≤draftStageVolume n 2 := by
    change (K:ℝ)≤(2:ℝ)^((m:ℝ)+log2 K)
    calc
      _ = (2:ℝ)^log2 K := (two_rpow_log2 hK).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hp' : (p:ℝ)≤primeFactor*K := by exact_mod_cast hp
  have hK' : (1:ℝ)≤K := by
    exact_mod_cast Nat.succ_le_of_lt (draft_choose_pos n)
  rw [(select_rotation_spec price cover).2.2]
  push_cast
  have h : (p:ℝ)+1≤((primeFactor:ℝ)+1)*draftStageVolume n 2 := by
    calc
      _ ≤ (primeFactor:ℝ)*K+K := add_le_add hp' hK'
      _ = ((primeFactor:ℝ)+1)*K := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hv (by positivity)
  calc
    _ ≤ (((primeFactor:ℝ)+1)*draftStageVolume n 2)*(cover.length+1) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

/-- Complete accounting for the rotation scan and both bucket joins at the draft's split.
The supplied histogram must give the exact counts of the unfiltered pairs. The kept-row
budget follows from the minimum rotation, the split sizes, and the lower bound on p. -/
theorem executable_bucket_runtime_envelope {p : ℕ} [NeZero p]
    (n primeFactor : ℕ) (hn : 17≤n) (split : BucketSplit) (target : Fin p)
    (price : Fin p → ℕ) (cover : List (Fin p))
    (baseCost : Fin 6 → ℝ) (baseOverhead : ℝ) (hb : 0≤baseOverhead)
    (contract : ∀ i, baseCost i≤baseOverhead*draftStageVolume n i) :
    let m := prefixLength n
    let j := layerRadius m
    let ℓ := outsideLeft n m j
    let K := m.choose j
    let result := rotatedBucketJoins split j target price cover
    let c : ℝ := cover.length
    let dL : ℝ := residueBucketDepth p 0
    let dR : ℝ := residueBucketDepth p j
    let factor := max (dL+2+(dL+4)*c) (dR+2+(dR+4)*c)
    (∀ r, price r=bucketHistogramSpec split j target r) →
    K≤2*p → p≤primeFactor*K →
    split.leftOuter.length+split.leftInner.length=m+ℓ →
    split.outerPrefix.length+split.innerPrefix.length=m →
    m+ℓ+(split.outerOutside.length+split.innerOutside.length)=n →
    ((binaryRecords split.leftOuter).1.length:ℝ)≤draftStageVolume n 3 →
    ((binaryRecords split.leftInner).1.length:ℝ)≤draftStageVolume n 3 →
    ((rightPartialRecords split.outerPrefix split.outerOutside j).1.length:ℝ)≤draftStageVolume n 4 →
    ((rightPartialRecords split.innerPrefix split.innerOutside j).1.length:ℝ)≤draftStageVolume n 4 →
    (∑ i : Fin 6, baseCost i)+(result.rotationVisits:ℝ)+result.left.2+result.right.2 ≤
      6144*(baseOverhead+((primeFactor:ℝ)+1)*(c+1)+factor+4*c)*
        ((m:ℝ)+1)^2*(2:ℝ)^((432838/1000000:ℝ)*n) := by
  dsimp only
  intro hprice hlow hhigh hleft hprefix houtside hlo hli hro hri
  let j := layerRadius (prefixLength n)
  let selected := selectRotation price cover
  let allowed := cover.map (· + selected.1.1)
  let c : ℝ := cover.length
  let cost (i : Fin 6) := baseCost i+if i=2 then (selected.2:ℝ) else 0
  let overhead := baseOverhead+((primeFactor:ℝ)+1)*(c+1)
  have hcost (i : Fin 6) : cost i≤overhead*draftStageVolume n i := by
    have hv := draft_stage_volume_nonneg n i
    by_cases hi : i=2
    · subst i
      simp only [cost]
      rw [show overhead*draftStageVolume n 2=
          baseOverhead*draftStageVolume n 2+
            ((primeFactor:ℝ)+1)*(c+1)*draftStageVolume n 2 by unfold overhead; ring]
      exact add_le_add (contract 2) (rotation_visits_stage n primeFactor price cover hhigh)
    · simp only [cost, if_neg hi, add_zero]
      have he : baseOverhead≤overhead := le_add_of_nonneg_right (by unfold c; positivity)
      exact (contract i).trans (mul_le_mul_of_nonneg_right he hv)
  have hsum : (∑ i : Fin 6, cost i)=(∑ i : Fin 6, baseCost i)+(selected.2:ℝ) := by
    simp [cost, Finset.sum_add_distrib]
  have hrows := rotated_bucket_kept_row_budget n hn split target price cover
    hprice hlow hleft hprefix houtside
  have h := bucket_runtime_of_kept_rows n p split.outerPrefix.length split.innerPrefix.length hn
    (binaryRecords split.leftOuter).1 (binaryRecords split.leftInner).1
    (rightPartialRecords split.outerPrefix split.outerOutside j).1
    (rightPartialRecords split.innerPrefix split.innerOutside j).1
    (allowed.map Fin.val) (allowed.map (fun r => (target-r).val))
    cost overhead (2*c) (by unfold overhead c; positivity) (by unfold c; positivity)
    hcost hlo hli hro hri hrows
  simp only [List.length_map, allowed, hsum] at h
  convert h using 2
  unfold overhead c
  ring

/-! Packed histograms. Rank blocks have stride 2p, so adding two residues never
carries into the rank. The specification counts occurrences, including equal keys. -/

private def packDigits (width : ℕ) (atDigit : ℕ → ℕ) :
    ℕ → ℕ → ℕ × ℕ
  | 0, offset => (atDigit offset,width)
  | depth+1, offset =>
    let low := packDigits width atDigit depth offset
    let high := packDigits width atDigit depth (offset+2^depth)
    (low.1+(high.1 <<< (width*2^depth)),low.2+high.2+width*2^(depth+1))

private theorem pack_digits_sum (width : ℕ) (atDigit : ℕ → ℕ) (depth offset : ℕ) :
    (packDigits width atDigit depth offset).1 =
      ∑ i ∈ Finset.range (2^depth), atDigit (offset+i)*(2^width)^i := by
  induction depth generalizing offset with
  | zero => simp [packDigits]
  | succ depth ih =>
    simp only [packDigits, ih, Nat.shiftLeft_eq, pow_succ' 2 depth, two_mul]
    rw [Finset.sum_range_add, Finset.sum_mul, pow_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show offset+(2^depth+i)=offset+2^depth+i by omega, pow_add]
    ring

private theorem pack_digits_work (width : ℕ) (atDigit : ℕ → ℕ) (depth offset : ℕ) :
    (packDigits width atDigit depth offset).2=width*2^depth*(depth+1) := by
  induction depth generalizing offset with
  | zero => simp [packDigits]
  | succ depth ih => simp only [packDigits, ih, pow_succ]; ring

private inductive DigitTree
  | digit (value : ℕ)
  | branch (low high : DigitTree)

private def unpackDigits (width : ℕ) : ℕ → ℕ → DigitTree × ℕ
  | 0, value => (.digit (value &&& ((1 <<< width)-1)),width)
  | depth+1, value =>
    let half := width*2^depth
    let low := unpackDigits width depth (value &&& ((1 <<< half)-1))
    let high := unpackDigits width depth (value >>> half)
    (.branch low.1 high.1,low.2+high.2+width*2^(depth+1))

private def readDigit : DigitTree → ℕ → ℕ → ℕ
  | .digit value, _, _ => value
  | .branch low high, depth+1, i =>
    if i<2^depth then readDigit low depth i else readDigit high depth (i-2^depth)
  | .branch _ _, 0, _ => 0

private theorem unpack_digits_work (width depth value : ℕ) :
    (unpackDigits width depth value).2=width*2^depth*(depth+1) := by
  induction depth generalizing value with
  | zero => simp [unpackDigits]
  | succ depth ih => simp only [unpackDigits, ih, pow_succ]; ring

private theorem read_unpacked_digit (width depth value i : ℕ) (hi : i<2^depth) :
    readDigit (unpackDigits width depth value).1 depth i =
      value/(2^width)^i%(2^width) := by
  induction depth generalizing value i with
  | zero =>
    have he : i=0 := by simpa using hi
    subst i
    simp [unpackDigits, readDigit, Nat.one_shiftLeft]
  | succ depth ih =>
    simp only [unpackDigits, readDigit, Nat.one_shiftLeft]
    by_cases h : i<2^depth
    · rw [if_pos h, Nat.and_two_pow_sub_one_eq_mod, pow_mul, ih _ _ h]
      have he : 2^depth=i+(2^depth-i) := by omega
      rw [he, pow_add, Nat.mod_mul_right_div_self]
      exact Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))
    · have he : i=2^depth+(i-2^depth) := by omega
      have hi' : i-2^depth<2^depth := by rw [pow_succ] at hi; omega
      rw [if_neg h, Nat.shiftRight_eq_div_pow, pow_mul, ih _ _ hi',
        Nat.div_div_eq_div_mul, ← pow_add, ← he]

private theorem digit_of_bounded_sum (base size : ℕ) (digit : ℕ → ℕ) (i : ℕ)
    (hi : i<size) (hb : 0<base) (h : ∀ k<size, digit k<base) :
    (∑ k ∈ Finset.range size, digit k*base^k)/base^i%base=digit i := by
  induction size generalizing digit i with
  | zero => omega
  | succ size ih =>
    have he : (∑ k ∈ Finset.range (size+1), digit k*base^k)=
        digit 0+base*(∑ k ∈ Finset.range size, digit (k+1)*base^k) := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [pow_zero, mul_one]
      rw [Nat.add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [pow_succ]
      ring
    rw [he]
    cases i with
    | zero => simp [Nat.mod_eq_of_lt (h 0 (by omega))]
    | succ i =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hb,
        Nat.div_eq_of_lt (h 0 (by omega)), Nat.zero_add]
      exact ih (fun k => digit (k+1)) i (by omega) (fun k hk => h _ (by omega))

private def binValue (bins : Array ℕ) (key : ℕ) : ℕ := bins[key]?.getD 0

private def incrementBins : List ℕ → Array ℕ → Array ℕ
  | [], bins => bins
  | key::rest, bins => incrementBins rest (bins.setIfInBounds key (binValue bins key+1))

private theorem increment_bins_exact (keys : List ℕ) (bins : Array ℕ) (i : ℕ)
    (hi : i<bins.size) : binValue (incrementBins keys bins) i=binValue bins i+keys.count i := by
  induction keys generalizing bins with
  | nil => simp [incrementBins]
  | cons k rest ih =>
    rw [incrementBins, ih _ (by simpa using hi)]
    by_cases h : i=k
    · subst k
      simp [binValue, Array.getElem?_setIfInBounds_self_of_lt hi]
      omega
    · simp [binValue, Ne.symm h]

private theorem bin_value_counts (keys : List ℕ) (size i : ℕ) (hi : i<size) :
    binValue (incrementBins keys (Array.replicate size 0)) i=keys.count i := by
  rw [increment_bins_exact _ _ _ (by simpa using hi)]
  simp [binValue, hi]

private theorem sum_count_powers (keys : List ℕ) (base size : ℕ)
    (hk : ∀ i ∈ keys, i<size) :
    (∑ i ∈ Finset.range size, keys.count i*base^i)=(keys.map (fun i => base^i)).sum := by
  induction keys with
  | nil => simp
  | cons k rest ih =>
    have hb : k<size := hk k (by simp)
    have he (i : ℕ) : (k::rest).count i*base^i =
        rest.count i*base^i+(if k=i then base^i else 0) := by
      by_cases h : k=i <;> simp [h, Nat.add_mul]
    simp_rw [he, Finset.sum_add_distrib]
    rw [ih (fun i hi => hk i (List.mem_cons_of_mem k hi))]
    simp [Finset.sum_ite_eq, hb, Nat.add_comm]

private def pairKeys (xs ys : List ℕ) : List ℕ :=
  xs.flatMap (fun a => ys.map (fun b => a+b))

private theorem sum_pair_powers (xs ys : List ℕ) (base : ℕ) :
    ((pairKeys xs ys).map (fun i => base^i)).sum =
      (xs.map (fun i => base^i)).sum*(ys.map (fun i => base^i)).sum := by
  have hrow (a : ℕ) :
      (ys.map (fun b => base^(a+b))).sum=base^a*(ys.map (fun b => base^b)).sum := by
    induction ys with
    | nil => simp
    | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      rw [pow_add, Nat.mul_add]
  induction xs with
  | nil => simp [pairKeys]
  | cons a as ih =>
    simp only [pairKeys, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_map, Function.comp_def, List.map_cons, List.sum_cons, Nat.add_mul] at *
    rw [hrow, ih]

private theorem pair_keys_length (xs ys : List ℕ) :
    (pairKeys xs ys).length=xs.length*ys.length := by
  simp [pairKeys, List.length_flatMap, List.map_const']

private def packedMass (xs ys : List ℕ) : ℕ := (xs.length+1)*(ys.length+1)

private def packedWidth (xs ys : List ℕ) : ℕ := (packedMass xs ys).log2+1

private theorem packed_width_safe (xs ys : List ℕ) :
    packedMass xs ys<2^packedWidth xs ys := by
  have hp : 0<packedMass xs ys := by unfold packedMass; positivity
  exact (Nat.log2_lt hp.ne').mp (by unfold packedWidth; omega)

private structure PackedPairCounts where
  digits : DigitTree
  rowVisits : ℕ
  digitWork : ℕ
  operandBits : ℕ

private def packedOperand (width depth : ℕ) (keys : List ℕ) : ℕ × ℕ :=
  packDigits width (binValue (incrementBins keys (Array.replicate (2^depth) 0))) depth 0

private def packedPairCounts (depth : ℕ) (xs ys : List ℕ) : PackedPairCounts :=
  let size := 2^depth
  let width := packedWidth xs ys
  let x := packedOperand width depth xs
  let y := packedOperand width depth ys
  let product := x.1*y.1
  let digits := unpackDigits width (depth+1) product
  ⟨digits.1,xs.length+ys.length,2*size+x.2+y.2+digits.2,width*size⟩

private theorem packed_pair_counts_exact (depth : ℕ) (xs ys : List ℕ)
    (hx : ∀ i ∈ xs, i<2^depth) (hy : ∀ i ∈ ys, i<2^depth)
    (i : ℕ) (hi : i<2^(depth+1)) :
    readDigit (packedPairCounts depth xs ys).digits (depth+1) i=(pairKeys xs ys).count i := by
  have hpair : ∀ k ∈ pairKeys xs ys, k<2^(depth+1) := by
    intro k hk
    obtain ⟨a,ha,ha'⟩ := List.mem_flatMap.mp hk
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha'
    have hx' := hx a ha
    have hy' := hy b hb
    rw [pow_succ]
    omega
  have hpack (keys : List ℕ) (hk : ∀ k ∈ keys, k<2^depth) :
      (packDigits (packedWidth xs ys)
        (binValue (incrementBins keys (Array.replicate (2^depth) 0))) depth 0).1 =
        (keys.map (fun k => (2^packedWidth xs ys)^k)).sum := by
    rw [pack_digits_sum, ← sum_count_powers _ _ _ hk]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Nat.zero_add, bin_value_counts _ _ _ (Finset.mem_range.mp hk)]
  simp only [packedPairCounts, packedOperand]
  rw [read_unpacked_digit _ _ _ i hi, hpack xs hx, hpack ys hy, ← sum_pair_powers,
    ← sum_count_powers _ _ _ hpair]
  exact digit_of_bounded_sum _ _ _ i hi (by positivity) (fun k _ =>
    (List.count_le_length.trans ((pair_keys_length xs ys).le.trans
      (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)))).trans_lt (packed_width_safe xs ys))

private theorem sum_digits_lt (base size : ℕ) (digit : ℕ → ℕ)
    (h : ∀ k<size, digit k<base) :
    (∑ k ∈ Finset.range size, digit k*base^k)<base^size := by
  induction size with
  | zero => simp
  | succ size ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hl := ih (fun k hk => h _ (by omega))
    have hh := Nat.mul_le_mul_right (base^size) (Nat.succ_le_of_lt (h size (by omega)))
    rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul, Nat.mul_comm base (base^size)] at hh
    omega

private theorem packed_operand_fits (width depth : ℕ) (keys : List ℕ)
    (hk : keys.length<2^width) :
    (packedOperand width depth keys).1<2^(width*2^depth) := by
  rw [packedOperand, pack_digits_sum, pow_mul]
  apply sum_digits_lt
  intro k h
  rw [Nat.zero_add, bin_value_counts keys _ _ h]
  exact List.count_le_length.trans_lt hk

/-- The allocated operand capacity bounds both inputs, even when the opposite list
is empty. Twice that capacity suffices for the integer product. -/
theorem packed_operands_fit (depth : ℕ) (first second : List ℕ) :
    let w := packedWidth first second
    let b := (packedPairCounts depth first second).operandBits
    let x := (packedOperand w depth first).1
    let y := (packedOperand w depth second).1
    x<2^b ∧ y<2^b ∧ x*y<2^(2*b) := by
  have hf : first.length≤packedMass first second := by unfold packedMass; nlinarith
  have hs : second.length≤packedMass first second := by unfold packedMass; nlinarith
  have hx := packed_operand_fits (packedWidth first second) depth first
    (hf.trans_lt (packed_width_safe first second))
  have hy := packed_operand_fits (packedWidth first second) depth second
    (hs.trans_lt (packed_width_safe first second))
  refine ⟨hx,hy,?_⟩
  dsimp only
  let bits := packedWidth first second*2^depth
  change _<2^(2*bits)
  calc
    _ ≤ (2:ℕ)^bits*(packedOperand (packedWidth first second) depth second).1 :=
      Nat.mul_le_mul_right _ hx.le
    _ < (2:ℕ)^bits*2^bits := Nat.mul_lt_mul_of_pos_left hy (by positivity)
    _ = _ := by rw [← pow_add, two_mul]

private def histogramDepth (p cap : ℕ) : ℕ := Nat.clog 2 ((cap+1)*(2*p))

private def histogramKey (p : ℕ) (rank : ℕ) (value : ℤ) : ℕ :=
  bucketKey (2*p) rank (integerResidue p value)

private theorem histogram_key_fits {p cap rank : ℕ} (hp : 0<p) (hr : rank≤cap) (v : ℤ) :
    histogramKey p rank v<2^histogramDepth p cap := by
  have he : histogramDepth p cap=residueBucketDepth (2*p) cap := rfl
  rw [he]
  exact bucket_key_fits hr ((integer_residue_lt hp v).trans_le (by omega))

private theorem count_two_keys (xs : List ℕ) (a b : ℕ) (hab : a≠b) :
    xs.count a+xs.count b=xs.countP (fun k => (k == a) || (k == b)) := by
  induction xs with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.count_cons, List.countP_cons, beq_iff_eq, Bool.or_eq_true]
    by_cases ha : k=a <;> by_cases hb : k=b
    · exact (hab (ha.symm.trans hb)).elim
    all_goals (simp [ha, hb, hab, Ne.symm hab]; omega)

private theorem folded_residue {p s r : ℕ} (hp : 0<p) (hs : s<2*p) (hr : r<p) :
    s%p=r ↔ s=r ∨ s=r+p := by
  constructor
  · intro h
    have he := Nat.mod_add_div s p
    have hq : s/p<2 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
    have hcases (q : ℕ) (hq : q<2) : q=0 ∨ q=1 := by omega
    rcases hcases (s/p) hq with h0 | h1
    · exact Or.inl (by simpa [h, h0] using he.symm)
    · exact Or.inr (by simpa [h, h1] using he.symm)
  · rintro (rfl|rfl)
    · exact Nat.mod_eq_of_lt hr
    · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr]

private theorem folded_histogram_count {p : ℕ} [NeZero p] {α β : Type}
    (aRank : β → ℕ) (bRank : α → ℕ) (aKey : β → ℤ) (bKey : α → ℤ)
    (outer : List β) (inner : List α) (j : ℕ) (r : Fin p) :
    let sums := pairKeys
      (outer.map (fun a => histogramKey p (aRank a) (aKey a)))
      (inner.map (fun b => histogramKey p (bRank b) (bKey b)))
    sums.count (bucketKey (2*p) j r.val)+sums.count (bucketKey (2*p) j (r.val+p)) =
      (pairResidues aKey bKey (fun a b => aRank a+bRank b == j) outer inner).count r := by
  have hp := NeZero.pos p
  dsimp only
  rw [count_two_keys _ _ _ (by unfold bucketKey; omega), count_pair_residues]
  simp only [pairKeys, List.countP_flatMap, List.countP_map, List.map_map, Function.comp_def,
    ← List.countP_eq_length_filter]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  apply List.countP_congr
  intro b _
  let x := integerResidue p (aKey a)
  let y := integerResidue p (bKey b)
  have hs : x+y<2*p := by
    have hx := integer_residue_lt hp (aKey a)
    have hy := integer_residue_lt hp (bKey b)
    omega
  have he : histogramKey p (aRank a) (aKey a)+histogramKey p (bRank b) (bKey b) =
      bucketKey (2*p) (aRank a+bRank b) (x+y) := by
    unfold histogramKey bucketKey x y
    ring
  rw [he]
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    bucket_key_eq hs (r.isLt.trans_le (by omega : p≤2*p)),
    bucket_key_eq hs (by have := r.isLt; omega : r.val+p<2*p),
    integer_residue_add hp]
  change (_ ∧ x+y=r.val) ∨ (_ ∧ x+y=r.val+p) ↔ _ ∧ (x+y)%p=r.val
  rw [folded_residue hp hs r.isLt]
  tauto

/-- A dense histogram with separate counters for row work, digit work, and the
bit capacity of each operand of its integer multiplication. -/
structure PackedHistogram where
  bins : Array ℕ
  rowVisits : ℕ
  digitWork : ℕ
  operandBits : ℕ

private def buildRankedHistogram {p : ℕ} {α β : Type} (j : ℕ)
    (aRank : β → ℕ) (bRank : α → ℕ) (aKey : β → ℤ) (bKey : α → ℤ)
    (outer : List β) (inner : List α) : PackedHistogram :=
  let xs := outer.map (fun a => histogramKey p (aRank a) (aKey a))
  let ys := inner.map (fun b => histogramKey p (bRank b) (bKey b))
  let d := histogramDepth p j
  let packed := packedPairCounts d xs ys
  let bins := Array.ofFn (fun r : Fin p =>
    readDigit packed.digits (d+1) (bucketKey (2*p) j r.val)+
      readDigit packed.digits (d+1) (bucketKey (2*p) j (r.val+p)))
  ⟨bins,3*packed.rowVisits,
    packed.digitWork+p*(2*(d+2)+packedWidth xs ys+2),packed.operandBits⟩

private theorem bin_value_ofFn {p : ℕ} (f : Fin p → ℕ) (r : Fin p) :
    binValue (Array.ofFn f) r.val=f r := by
  simp [binValue]

private theorem ranked_histogram_exact {p : ℕ} [NeZero p] {α β : Type} (j : ℕ)
    (aRank : β → ℕ) (bRank : α → ℕ) (aKey : β → ℤ) (bKey : α → ℤ)
    (outer : List β) (inner : List α)
    (ha : ∀ a ∈ outer, aRank a≤j) (hb : ∀ b ∈ inner, bRank b≤j) (r : Fin p) :
    binValue (buildRankedHistogram (p := p) j aRank bRank aKey bKey outer inner).bins r.val =
      (pairResidues aKey bKey (fun a b => aRank a+bRank b == j) outer inner).count r := by
  let d := histogramDepth p j
  let xs := outer.map (fun a => histogramKey p (aRank a) (aKey a))
  let ys := inner.map (fun b => histogramKey p (bRank b) (bKey b))
  have hp := NeZero.pos p
  have hx : ∀ i ∈ xs, i<2^d := by
    intro i hi
    obtain ⟨a,ham,rfl⟩ := List.mem_map.mp hi
    exact histogram_key_fits hp (ha a ham) (aKey a)
  have hy : ∀ i ∈ ys, i<2^d := by
    intro i hi
    obtain ⟨b,hbm,rfl⟩ := List.mem_map.mp hi
    exact histogram_key_fits hp (hb b hbm) (bKey b)
  have hf (v : ℕ) (hv : v<2*p) : bucketKey (2*p) j v<2^(d+1) := by
    have hb := bucket_key_fits (Nat.le_refl j) hv
    change bucketKey (2*p) j v<2^d at hb
    exact hb.trans_le (by rw [pow_succ]; omega)
  simp only [buildRankedHistogram, bin_value_ofFn]
  rw [packed_pair_counts_exact d xs ys hx hy _ (hf _ (by have := r.isLt; omega)),
    packed_pair_counts_exact d xs ys hx hy _ (hf _ (by have := r.isLt; omega))]
  exact folded_histogram_count aRank bRank aKey bKey outer inner j r

/-- Build the left and right histograms with one product for each side. The right
product packs every rank in the same operands and extracts only the required total rank. -/
def buildBucketHistograms (p : ℕ) (split : BucketSplit) (j : ℕ) :
    PackedHistogram × PackedHistogram :=
  (buildRankedHistogram (p := p) 0 (fun _ => 0) (fun _ => 0) Prod.fst Prod.fst
      (binaryRecords split.leftOuter).1 (binaryRecords split.leftInner).1,
   buildRankedHistogram (p := p) j (rightRank split.outerPrefix.length)
      (rightRank split.innerPrefix.length) Prod.fst Prod.fst
      (rightPartialRecords split.outerPrefix split.outerOutside j).1
      (rightPartialRecords split.innerPrefix split.innerOutside j).1)

def packedBucketPrice {p : ℕ} [NeZero p] (hist : PackedHistogram × PackedHistogram)
    (target r : Fin p) : ℕ :=
  binValue hist.1.bins r.val+binValue hist.2.bins (target-r).val

theorem packed_bucket_histograms_exact {p : ℕ} [NeZero p] (split : BucketSplit) (j : ℕ)
    (target r : Fin p) :
    packedBucketPrice (buildBucketHistograms p split j) target r=bucketHistogramSpec split j target r := by
  simp only [packedBucketPrice, buildBucketHistograms, bucketHistogramSpec, combinedPrice,
    rawLeft, rawRight, leftPairResidues, rightPairResidues]
  rw [ranked_histogram_exact _ _ _ _ _ _ _ (fun _ _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _),
    ranked_histogram_exact _ (rightRank split.outerPrefix.length) (rightRank split.innerPrefix.length)
      _ _ _ _
      (fun a ha => right_partial_rank_le split.outerPrefix split.outerOutside j a ha)
      (fun b hb => right_partial_rank_le split.innerPrefix split.innerOutside j b hb)]
  rfl

private def histogramWidth (first second : ℕ) : ℕ := ((first+1)*(second+1)).log2+1

private theorem ranked_histogram_work {p : ℕ} {α β : Type} (j : ℕ)
    (aRank : β → ℕ) (bRank : α → ℕ) (aKey : β → ℤ) (bKey : α → ℤ)
    (outer : List β) (inner : List α) :
    let hist := buildRankedHistogram (p := p) j aRank bRank aKey bKey outer inner
    let d := histogramDepth p j
    let w := histogramWidth outer.length inner.length
    hist.rowVisits=3*(outer.length+inner.length) ∧
    hist.digitWork=2^d*(2+2*w*(d+1)+2*w*(d+2))+p*(2*(d+2)+w+2) ∧
    hist.operandBits=w*2^d := by
  simp only [buildRankedHistogram, packedPairCounts, packedOperand, pack_digits_work, unpack_digits_work,
    List.length_map, packedWidth, packedMass, histogramWidth, pow_succ]
  exact ⟨trivial,by ring,trivial⟩

private theorem histogram_size_le (p j : ℕ) (hp : 0<p) :
    2^histogramDepth p j≤4*(j+1)*p := by
  let v := (j+1)*(2*p)
  have hv : 1<v := by unfold v; nlinarith
  have h := Nat.pow_pred_clog_lt_self (by decide : 1<2) hv
  have hpos := Nat.clog_pos (by decide : 1<2) hv
  have hpow : 2^Nat.clog 2 v=(2:ℕ)^(Nat.clog 2 v).pred*2 := by
    rw [← pow_succ]
    congr 1
    exact (Nat.succ_pred_eq_of_pos hpos).symm
  change 2^Nat.clog 2 v≤_
  rw [hpow]
  unfold v at h
  nlinarith

/-- The coefficient of p in the construction's charged dense work. The multiplier
allowance is charged per bit of operand capacity, covering both input operands. -/
def packedHistogramFactor (p cap width : ℕ) (mulAllowance : ℝ) : ℝ :=
  let d : ℝ := histogramDepth p cap
  4*((cap:ℝ)+1)*(2+4*width*(d+2)+mulAllowance*width)+(2*(d+2)+width+2)

private theorem ranked_histogram_stage {p : ℕ} {α β : Type} (hp : 0<p) (j : ℕ)
    (aRank : β → ℕ) (bRank : α → ℕ) (aKey : β → ℤ) (bKey : α → ℤ)
    (outer : List β) (inner : List α) (volume allowance : ℝ)
    (ha : 0≤allowance) (ho : (outer.length:ℝ)≤volume) (hi : (inner.length:ℝ)≤volume) :
    let hist := buildRankedHistogram (p := p) j aRank bRank aKey bKey outer inner
    (hist.rowVisits:ℝ)≤6*volume ∧
    (hist.digitWork:ℝ)+allowance*hist.operandBits≤
      packedHistogramFactor p j (histogramWidth outer.length inner.length) allowance*p := by
  let d := histogramDepth p j
  let w := histogramWidth outer.length inner.length
  obtain ⟨hv,hd,hm⟩ := ranked_histogram_work (p := p) j aRank bRank aKey bKey outer inner
  dsimp only
  rw [hv,hd,hm]
  push_cast
  constructor
  · linarith
  · have hsize : (2:ℝ)^d≤4*((j:ℝ)+1)*p := by
      exact_mod_cast histogram_size_le p j hp
    have hcoeff : 2+2*(w:ℝ)*((d:ℝ)+1)+2*w*((d:ℝ)+2)+allowance*w ≤
        2+4*w*((d:ℝ)+2)+allowance*w := by
      nlinarith [Nat.cast_nonneg (α := ℝ) w]
    change (2:ℝ)^d*(2+2*(w:ℝ)*((d:ℝ)+1)+2*w*((d:ℝ)+2))+
      p*(2*((d:ℝ)+2)+w+2)+allowance*(w*(2:ℝ)^d)≤_
    calc
      _ = (2:ℝ)^d*(2+2*(w:ℝ)*((d:ℝ)+1)+2*w*((d:ℝ)+2)+allowance*w)+
          p*(2*((d:ℝ)+2)+w+2) := by ring
      _ ≤ (4*((j:ℝ)+1)*p)*(2+4*w*((d:ℝ)+2)+allowance*w)+p*(2*((d:ℝ)+2)+w+2) := by
        exact add_le_add (mul_le_mul hsize hcoeff (by positivity) (by positivity)) le_rfl
      _ = _ := by unfold packedHistogramFactor d w; ring

private theorem histogram_width_le (first second a b : ℕ) (ha : first≤2^a)
    (hb : second≤2^b) : histogramWidth first second≤a+b+3 := by
  have h₁ : first+1≤2^(a+1) := by
    have h := Nat.one_le_pow a 2 (by decide)
    rw [pow_succ]
    omega
  have h₂ : second+1≤2^(b+1) := by
    have h := Nat.one_le_pow b 2 (by decide)
    rw [pow_succ]
    omega
  have hp : 0<(first+1)*(second+1) := by positivity
  have h := Nat.mul_le_mul h₁ h₂
  rw [← pow_add] at h
  have hs : (first+1)*(second+1)<2^(a+b+3) := by
    apply lt_of_le_of_lt h
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hlog := (Nat.log2_lt hp.ne').mpr hs
  unfold histogramWidth
  omega

private def leftHistogramWidth (split : BucketSplit) : ℕ :=
  histogramWidth (binaryRecords split.leftOuter).1.length (binaryRecords split.leftInner).1.length

private def rightHistogramWidth (split : BucketSplit) (j : ℕ) : ℕ :=
  histogramWidth (rightPartialRecords split.outerPrefix split.outerOutside j).1.length
    (rightPartialRecords split.innerPrefix split.innerOutside j).1.length

theorem bucket_histogram_widths (split : BucketSplit) (j : ℕ) :
    leftHistogramWidth split≤split.leftOuter.length+split.leftInner.length+3 ∧
    rightHistogramWidth split j≤split.outerPrefix.length+split.innerPrefix.length+
      split.outerOutside.length+split.innerOutside.length+2*j+3 := by
  constructor
  · exact histogram_width_le _ _ _ _ (binary_records_length _).le (binary_records_length _).le
  · have h := histogram_width_le _ _ _ _
      (right_partial_records_length split.outerPrefix split.outerOutside j)
      (right_partial_records_length split.innerPrefix split.innerOutside j)
    change rightHistogramWidth split j≤_ at h
    omega

private def bucketHistogramStageFactor (p : ℕ) (split : BucketSplit) (j : ℕ)
    (allowance : ℝ) : ℝ :=
  packedHistogramFactor p 0 (leftHistogramWidth split) allowance+
    packedHistogramFactor p j (rightHistogramWidth split j) allowance

private theorem histogram_factor_nonneg (p j w : ℕ) (allowance : ℝ) (ha : 0≤allowance) :
    0≤packedHistogramFactor p j w allowance := by unfold packedHistogramFactor; positivity

private theorem draft_binomial_le_cover_volume (n : ℕ) :
    ((prefixLength n).choose (layerRadius (prefixLength n)):ℝ)≤draftStageVolume n 2 := by
  let m := prefixLength n
  let K := m.choose (layerRadius m)
  have hK : (0:ℝ)<K := by exact_mod_cast draft_choose_pos n
  change (K:ℝ)≤(2:ℝ)^((m:ℝ)+log2 K)
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2), two_rpow_log2 hK]
  have hm : (1:ℝ)≤(2:ℝ)^(m:ℝ) := Real.one_le_rpow (by norm_num) (by positivity)
  simpa using mul_le_mul_of_nonneg_right hm hK.le

structure PackedBucketRun (p : ℕ) where
  histograms : PackedHistogram × PackedHistogram
  result : RotatedBucketResult p

/-- Build the packed histogram lookup tables and pass them to the rotation and joins. -/
def runPackedBuckets {p : ℕ} [NeZero p] (split : BucketSplit) (j : ℕ)
    (target : Fin p) (cover : List (Fin p)) : PackedBucketRun p :=
  let hist := buildBucketHistograms p split j
  ⟨hist,rotatedBucketJoins split j target (packedBucketPrice hist target) cover⟩

/-- Histogram construction, rotation, and both joins, in the counted execution model.
The multiplication charge is allowance times the bit capacity per operand. A bit-time
implementation supplies the allowance for multiplying two integers of that capacity.
Partial-list generation and the other stages remain in baseCost. -/
theorem packed_bucket_runtime_envelope {p : ℕ} [NeZero p]
    (n primeFactor : ℕ) (hn : 17≤n) (split : BucketSplit) (target : Fin p)
    (cover : List (Fin p)) (baseCost : Fin 6 → ℝ) (baseOverhead allowance : ℝ)
    (hb : 0≤baseOverhead) (ha : 0≤allowance)
    (contract : ∀ i, baseCost i≤baseOverhead*draftStageVolume n i) :
    let m := prefixLength n
    let j := layerRadius m
    let ℓ := outsideLeft n m j
    let K := m.choose j
    let run := runPackedBuckets split j target cover
    let leftHist := run.histograms.1
    let rightHist := run.histograms.2
    let c : ℝ := cover.length
    let dL : ℝ := residueBucketDepth p 0
    let dR : ℝ := residueBucketDepth p j
    let probes := max (dL+2+(dL+4)*c) (dR+2+(dR+4)*c)
    let overhead := max 6 ((primeFactor:ℝ)*bucketHistogramStageFactor p split j allowance)
    K≤2*p → p≤primeFactor*K →
    split.leftOuter.length+split.leftInner.length=m+ℓ →
    split.outerPrefix.length+split.innerPrefix.length=m →
    m+ℓ+(split.outerOutside.length+split.innerOutside.length)=n →
    ((binaryRecords split.leftOuter).1.length:ℝ)≤draftStageVolume n 3 →
    ((binaryRecords split.leftInner).1.length:ℝ)≤draftStageVolume n 3 →
    ((rightPartialRecords split.outerPrefix split.outerOutside j).1.length:ℝ)≤draftStageVolume n 4 →
    ((rightPartialRecords split.innerPrefix split.innerOutside j).1.length:ℝ)≤draftStageVolume n 4 →
    (∑ i : Fin 6, baseCost i)+(leftHist.rowVisits:ℝ)+rightHist.rowVisits+
      leftHist.digitWork+rightHist.digitWork+allowance*(leftHist.operandBits+rightHist.operandBits)+
      run.result.rotationVisits+run.result.left.2+run.result.right.2 ≤
      6144*(baseOverhead+overhead+((primeFactor:ℝ)+1)*(c+1)+probes+4*c)*
        ((m:ℝ)+1)^2*(2:ℝ)^((432838/1000000:ℝ)*n) := by
  dsimp only
  intro hlow hhigh hleft hprefix houtside hlo hli hro hri
  let j := layerRadius (prefixLength n)
  let hist := buildBucketHistograms p split j
  let dense : ℝ := hist.1.digitWork+hist.2.digitWork+allowance*(hist.1.operandBits+hist.2.operandBits)
  let factor := bucketHistogramStageFactor p split j allowance
  let overhead := max 6 ((primeFactor:ℝ)*factor)
  let extra : Fin 6 → ℝ := ![0,0,dense,(hist.1.rowVisits:ℝ),(hist.2.rowVisits:ℝ),0]
  let cost (i : Fin 6) := baseCost i+extra i
  obtain ⟨hLrows,hLdense⟩ := ranked_histogram_stage (NeZero.pos p) 0
    (fun _ => 0) (fun _ => 0) Prod.fst Prod.fst
    (binaryRecords split.leftOuter).1 (binaryRecords split.leftInner).1 _ allowance ha hlo hli
  obtain ⟨hRrows,hRdense⟩ := ranked_histogram_stage (NeZero.pos p) j
    (rightRank split.outerPrefix.length) (rightRank split.innerPrefix.length) Prod.fst Prod.fst
    (rightPartialRecords split.outerPrefix split.outerOutside j).1
    (rightPartialRecords split.innerPrefix split.innerOutside j).1 _ allowance ha hro hri
  have hL : (hist.1.rowVisits:ℝ)≤6*draftStageVolume n 3 := hLrows
  have hR : (hist.2.rowVisits:ℝ)≤6*draftStageVolume n 4 := hRrows
  have hfactor : 0≤factor :=
    add_nonneg (histogram_factor_nonneg _ _ _ _ ha) (histogram_factor_nonneg _ _ _ _ ha)
  have hmod : (p:ℝ)≤(primeFactor:ℝ)*draftStageVolume n 2 := by
    refine (show (p:ℝ)≤(primeFactor:ℝ)*(prefixLength n).choose j by exact_mod_cast hhigh).trans ?_
    exact mul_le_mul_of_nonneg_left (draft_binomial_le_cover_volume n) (by positivity)
  have hdense : dense≤((primeFactor:ℝ)*factor)*draftStageVolume n 2 := by
    calc
      dense ≤ factor*p := by
        have h := add_le_add hLdense hRdense
        change (hist.1.digitWork:ℝ)+allowance*hist.1.operandBits+
          ((hist.2.digitWork:ℝ)+allowance*hist.2.operandBits)≤_ at h
        change _≤packedHistogramFactor p 0 (leftHistogramWidth split) allowance*p+
          packedHistogramFactor p j (rightHistogramWidth split j) allowance*p at h
        unfold dense factor bucketHistogramStageFactor
        linarith
      _ ≤ factor*((primeFactor:ℝ)*draftStageVolume n 2) :=
        mul_le_mul_of_nonneg_left hmod hfactor
      _ = _ := by ring
  have hbase : 0≤overhead := le_trans (by norm_num) (le_max_left _ _)
  have hExtra (i : Fin 6) : extra i≤overhead*draftStageVolume n i := by
    fin_cases i <;> simp [extra] <;>
      first
      | exact mul_nonneg hbase (draft_stage_volume_nonneg n _)
      | exact hdense.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (draft_stage_volume_nonneg n _))
      | exact hL.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (draft_stage_volume_nonneg n _))
      | exact hR.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (draft_stage_volume_nonneg n _))
  have hc (i : Fin 6) : cost i≤(baseOverhead+overhead)*draftStageVolume n i := by
    unfold cost
    rw [add_mul]
    exact add_le_add (contract i) (hExtra i)
  have h := executable_bucket_runtime_envelope n primeFactor hn split target
    (packedBucketPrice hist target) cover cost (baseOverhead+overhead) (add_nonneg hb hbase)
    hc (packed_bucket_histograms_exact split j target) hlow hhigh hleft hprefix houtside hlo hli hro hri
  have hsum : (∑ i : Fin 6, cost i)=(∑ i : Fin 6, baseCost i)+dense+
      (hist.1.rowVisits:ℝ)+hist.2.rowVisits := by
    simp [cost, Finset.sum_add_distrib, Fin.sum_univ_succ, extra]
    ring
  rw [hsum] at h
  convert h using 2
  unfold runPackedBuckets dense hist
  ring

/-! The exact integer-key join. Sorting and searching both carry visit counts. -/

private def keyLE {α : Type} (key : α → ℤ) (a b : α) : Bool := decide (key a≤key b)

private def mergeExact {α : Type} (key : α → ℤ) :
    (xs ys : List α) → List α × ℕ
  | [], ys => (ys,0)
  | xs, [] => (xs,0)
  | a::as, b::bs =>
    if keyLE key a b then
      let tail := mergeExact key as (b::bs)
      (a::tail.1,tail.2+1)
    else
      let tail := mergeExact key (a::as) bs
      (b::tail.1,tail.2+1)
termination_by xs ys => xs.length+ys.length

private theorem merge_exact_spec {α : Type} (key : α → ℤ) (xs ys : List α) :
    (mergeExact key xs ys).1=xs.merge ys (keyLE key) ∧
      (mergeExact key xs ys).2≤xs.length+ys.length := by
  cases xs with
  | nil => simp [mergeExact]
  | cons a as =>
    cases ys with
    | nil => simp [mergeExact]
    | cons b bs =>
      by_cases h : keyLE key a b
      · have ih := merge_exact_spec key as (b::bs)
        simp [mergeExact, h, ih.1]
        simp only [List.length_cons] at ih ⊢
        omega
      · have ih := merge_exact_spec key (a::as) bs
        simp [mergeExact, h, ih.1]
        simp only [List.length_cons] at ih ⊢
        omega
termination_by xs.length+ys.length

private def exactSort {α : Type} (key : α → ℤ) : ℕ → List α → List α × ℕ
  | 0, xs => (xs,0)
  | _+1, [] => ([],0)
  | _+1, [a] => ([a],0)
  | depth+1, a::b::rest =>
    let rows := a::b::rest
    let halves := rows.splitAt ((rows.length+1)/2)
    let low := exactSort key depth halves.1
    let high := exactSort key depth halves.2
    let result := mergeExact key low.1 high.1
    (result.1,low.2+high.2+result.2+2*rows.length)

private theorem exact_sort_perm {α : Type} (key : α → ℤ) (depth : ℕ) (rows : List α) :
    (exactSort key depth rows).1.Perm rows := by
  induction depth generalizing rows with
  | zero => simp [exactSort]
  | succ depth ih =>
    rcases rows with _ | ⟨a, _ | ⟨b,rest⟩⟩
    · simp [exactSort]
    · simp [exactSort]
    · simp only [exactSort, (merge_exact_spec key _ _).1, List.splitAt_eq]
      exact (List.merge_perm_append (keyLE key)).trans
        (((ih _).append (ih _)).trans (List.Perm.of_eq (List.take_append_drop _ _)))

private theorem exact_sort_sorted {α : Type} (key : α → ℤ) (depth : ℕ) (rows : List α)
    (hsize : rows.length≤2^depth) : (exactSort key depth rows).1.Pairwise (fun a b => keyLE key a b) := by
  induction depth generalizing rows with
  | zero =>
    rcases rows with _ | ⟨a, _ | ⟨b,rest⟩⟩
    · simp [exactSort]
    · simp [exactSort]
    · simp at hsize
  | succ depth ih =>
    rcases rows with _ | ⟨a, _ | ⟨b,rest⟩⟩
    · simp [exactSort]
    · simp [exactSort]
    · simp only [exactSort, (merge_exact_spec key _ _).1, List.splitAt_eq]
      apply List.pairwise_merge
      · intro x y z
        simp only [keyLE, decide_eq_true_eq]
        exact le_trans
      · intro x y
        simp only [keyLE, Bool.or_eq_true, decide_eq_true_eq]
        exact le_total _ _
      · apply ih
        simp only [List.length_take, List.length_cons] at ⊢
        rw [pow_succ] at hsize
        simp only [List.length_cons] at hsize
        omega
      · apply ih
        simp only [List.length_drop, List.length_cons]
        rw [pow_succ] at hsize
        simp only [List.length_cons] at hsize
        omega

private theorem exact_sort_visits {α : Type} (key : α → ℤ) (depth : ℕ) (rows : List α) :
    (exactSort key depth rows).2≤3*depth*rows.length := by
  induction depth generalizing rows with
  | zero => simp [exactSort]
  | succ depth ih =>
    rcases rows with _ | ⟨a, _ | ⟨b,rest⟩⟩
    · simp [exactSort]
    · simp [exactSort]
    · let rows := a::b::rest
      let halves := rows.splitAt ((rows.length+1)/2)
      have hsum : halves.1.length+halves.2.length=rows.length := by
        simp [halves, List.length_take, List.length_drop]
        omega
      have hm := (merge_exact_spec key (exactSort key depth halves.1).1
        (exactSort key depth halves.2).1).2
      rw [(exact_sort_perm key depth _).length_eq, (exact_sort_perm key depth _).length_eq, hsum] at hm
      have hsub := Nat.add_le_add (ih halves.1) (ih halves.2)
      rw [← Nat.mul_add, hsum] at hsub
      change (exactSort key depth halves.1).2+(exactSort key depth halves.2).2+
        (mergeExact key (exactSort key depth halves.1).1 (exactSort key depth halves.2).1).2+
          2*rows.length≤_
      rw [show 3*(depth+1)*rows.length=3*depth*rows.length+3*rows.length by ring]
      omega

private def exactDepth (count : ℕ) : ℕ := Nat.clog 2 (count+1)

private theorem exact_depth_fits (count : ℕ) : count<2^exactDepth count :=
  Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) _)

/-- Search the half-open interval [lo, lo+count). Fuel bounds the number of probes. -/
private def exactLookup {α : Type} (key : α → ℤ) (rows : Array α) (wanted : ℤ) :
    ℕ → ℕ → ℕ → Option α × ℕ
  | 0, _, _ => (none,0)
  | _+1, _, 0 => (none,0)
  | fuel+1, lo, count+1 =>
    let half := (count+1)/2
    let mid := lo+half
    match rows[mid]? with
    | none => (none,1)
    | some a =>
      if key a=wanted then (some a,1)
      else
        let tail := if wanted<key a then exactLookup key rows wanted fuel lo half
          else exactLookup key rows wanted fuel (mid+1) (count-half)
        (tail.1,tail.2+1)

private theorem exact_lookup_visits {α : Type} (key : α → ℤ) (rows : Array α) (wanted : ℤ)
    (fuel lo count : ℕ) : (exactLookup key rows wanted fuel lo count).2≤fuel := by
  induction fuel generalizing lo count with
  | zero => simp [exactLookup]
  | succ fuel ih =>
    cases count with
    | zero => simp [exactLookup]
    | succ count =>
      simp only [exactLookup]
      split
      · omega
      · split
        · omega
        · split <;> have := ih (lo := lo) (count := (count+1)/2) <;>
            have := ih (lo := lo+(count+1)/2+1) (count := count-(count+1)/2) <;> omega

private def ArrayKeysSorted {α : Type} (key : α → ℤ) (rows : Array α) : Prop :=
  ∀ i k (hi : i<rows.size) (hk : k<rows.size), i≤k → key rows[i]≤key rows[k]

private def exactWindow {α : Type} (rows : Array α) (lo count : ℕ) (row : α) : Prop :=
  ∃ i, lo ≤ i ∧ i < lo + count ∧ rows[i]? = some row

private theorem exact_lookup_spec {α : Type} (key : α → ℤ) (rows : Array α) (wanted : ℤ)
    (hs : ArrayKeysSorted key rows) (fuel lo count : ℕ)
    (hc : lo+count≤rows.size) (hf : count<2^fuel) :
    let result := (exactLookup key rows wanted fuel lo count).1
    (∀ a, result=some a → exactWindow rows lo count a ∧ key a=wanted) ∧
    (result=none ↔ ¬∃ a, exactWindow rows lo count a ∧ key a=wanted) := by
  induction fuel generalizing lo count with
  | zero =>
    have he : count=0 := by simpa using hf
    subst count
    simp [exactLookup, exactWindow]
    intro _ _ _ _
    omega
  | succ fuel ih =>
    cases count with
    | zero =>
      simp [exactLookup, exactWindow]
      intro _ _ _ _
      omega
    | succ count =>
      let half := (count+1)/2
      let mid := lo+half
      have hm : mid<rows.size := by dsimp [mid, half]; omega
      let a := rows[mid]'hm
      have hget : rows[mid]?=some a := getElem?_pos rows mid hm
      have hpow : count+1<2^fuel*2 := by simpa only [pow_succ] using hf
      have hval (i : ℕ) (hi : i<rows.size) (b : α) (hb : rows[i]?=some b) :
          rows[i]'hi=b := Option.some.inj ((getElem?_pos rows i hi).symm.trans hb)
      simp only [exactLookup]
      rw [show rows[lo+(count+1)/2]?=some a from hget]
      by_cases hk : key a=wanted
      · simp only [if_pos hk]
        have ha : exactWindow rows lo (count+1) a := ⟨mid,
          by dsimp [mid]; omega, by dsimp [mid,half]; omega,hget⟩
        constructor
        · intro b hb
          cases hb
          exact ⟨ha,hk⟩
        · simp
          exact ⟨a,ha,hk⟩
      · simp only [if_neg hk]
        by_cases hleft : wanted<key a
        · simp only [if_pos hleft]
          obtain ⟨hy,hn⟩ := ih lo half (by dsimp [half]; omega)
            (by dsimp [half]; omega)
          constructor
          · intro b hb
            obtain ⟨⟨i,hil,hiu,hi⟩,he⟩ := hy b hb
            exact ⟨⟨i,hil,by dsimp [half] at hiu; omega,hi⟩,he⟩
          · rw [hn]
            apply not_congr
            constructor
            · rintro ⟨b,⟨i,hil,hiu,hi⟩,he⟩
              exact ⟨b,⟨i,hil,by dsimp [half] at *; omega,hi⟩,he⟩
            · rintro ⟨b,⟨i,hil,hiu,hi⟩,he⟩
              have hib : i<rows.size := by omega
              have hbefore : i<mid := by
                by_contra hn'
                have hord := hs mid i hm hib (by omega)
                rw [hval i hib b hi, he] at hord
                change key a≤wanted at hord
                omega
              exact ⟨b,⟨i,hil,hbefore,hi⟩,he⟩
        · simp only [if_neg hleft]
          obtain ⟨hy,hn⟩ := ih (mid+1) (count-half)
            (by dsimp [mid,half]; omega) (by dsimp [half]; omega)
          constructor
          · intro b hb
            obtain ⟨⟨i,hil,hiu,hi⟩,he⟩ := hy b hb
            exact ⟨⟨i,by dsimp [mid] at hil; omega,
              by dsimp [mid,half] at hiu; omega,hi⟩,he⟩
          · rw [hn]
            apply not_congr
            constructor
            · rintro ⟨b,⟨i,hil,hiu,hi⟩,he⟩
              exact ⟨b,⟨i,by dsimp [mid] at hil; omega,
                by dsimp [mid,half] at hiu; omega,hi⟩,he⟩
            · rintro ⟨b,⟨i,hil,hiu,hi⟩,he⟩
              have hib : i<rows.size := by omega
              have hafter : mid < i := by
                by_contra hn'
                have hord := hs i mid hib hm (by omega)
                rw [hval i hib b hi, he] at hord
                change wanted≤key a at hord
                omega
              exact ⟨b,⟨i,by omega,by dsimp [mid,half] at *; omega,hi⟩,he⟩

private theorem full_window_iff {α : Type} (rows : Array α) (a : α) :
    exactWindow rows 0 rows.size a ↔ a∈rows := by
  rw [exactWindow, Array.mem_iff_getElem?]
  constructor
  · rintro ⟨i,_,_,hi⟩
    exact ⟨i,hi⟩
  · rintro ⟨i,hi⟩
    have h : i<rows.size := by
      by_contra hn
      rw [getElem?_neg rows i hn] at hi
      cases hi
    exact ⟨i,Nat.zero_le _,by simpa using h,hi⟩

private theorem array_sorted_of_exact_sort {α : Type} (key : α → ℤ) (rows : List α)
    (depth : ℕ) (h : rows.length≤2^depth) :
    ArrayKeysSorted key (exactSort key depth rows).1.toArray := by
  intro i j hi hj hij
  by_cases he : i=j
  · subst j
    exact le_rfl
  · have hw := List.pairwise_iff_getElem.mp (exact_sort_sorted key depth rows h)
      i j (by simpa using hi) (by simpa using hj) (by omega)
    simpa [keyLE] using hw

private def scanExact {α β γ : Type} (leftKey : α → ℤ) (rightKey : β → ℤ)
    (decode : α → β → Option γ) (target : ℤ) (rows : Array α)
    (fuel decodeCharge : ℕ) : List β → Option γ × ℕ
  | [] => (none,0)
  | b::rest =>
    let hit := exactLookup leftKey rows (target-rightKey b) fuel 0 rows.size
    let step := match hit.1 with
      | none => (none,1+hit.2)
      | some a => (decode a b,1+hit.2+decodeCharge)
    match step.1 with
    | some witness => (some witness,step.2)
    | none =>
      let tail := scanExact leftKey rightKey decode target rows fuel decodeCharge rest
      (tail.1,step.2+tail.2)

private theorem scan_exact_visits {α β γ : Type} (leftKey : α → ℤ) (rightKey : β → ℤ)
    (decode : α → β → Option γ) (target : ℤ) (rows : Array α)
    (fuel decodeCharge : ℕ) (right : List β) :
    (scanExact leftKey rightKey decode target rows fuel decodeCharge right).2≤
      (fuel+1+decodeCharge)*right.length := by
  induction right with
  | nil => simp [scanExact]
  | cons b rest ih =>
    have h := exact_lookup_visits leftKey rows (target-rightKey b) fuel 0 rows.size
    cases he : (exactLookup leftKey rows (target-rightKey b) fuel 0 rows.size).1 with
    | none => simp [scanExact, he, Nat.mul_succ]; omega
    | some a => cases hd : decode a b <;> simp [scanExact, he, hd, Nat.mul_succ] <;> omega

private theorem scan_exact_spec {α β γ : Type} (leftKey : α → ℤ) (rightKey : β → ℤ)
    (decode : α → β → Option γ) (target : ℤ) (rows : Array α)
    (fuel decodeCharge : ℕ) (right : List β) (hsize : rows.size<2^fuel)
    (hs : ArrayKeysSorted leftKey rows)
    (hu : ∀ a ∈ rows, ∀ b ∈ rows, leftKey a=leftKey b → a=b) :
    let ans := (scanExact leftKey rightKey decode target rows fuel decodeCharge right).1
    (∀ w, ans=some w → ∃ a ∈ rows, ∃ b ∈ right, leftKey a+rightKey b=target ∧ decode a b=some w) ∧
    (ans=none ↔ ¬∃ a ∈ rows, ∃ b ∈ right, leftKey a+rightKey b=target ∧ (decode a b).isSome) := by
  induction right with
  | nil => simp [scanExact]
  | cons b rest ih =>
    let hit := exactLookup leftKey rows (target-rightKey b) fuel 0 rows.size
    have hh := exact_lookup_spec leftKey rows (target-rightKey b) hs fuel 0 rows.size
      (by simp) hsize
    have htail : ∀ w, (scanExact leftKey rightKey decode target rows fuel decodeCharge rest).1=some w →
        ∃ a ∈ rows, ∃ c ∈ b::rest, leftKey a+rightKey c=target ∧ decode a c=some w := by
      intro w hw
      obtain ⟨a,ha,c,hc,hk,hd⟩ := ih.1 w hw
      exact ⟨a,ha,c,List.mem_cons_of_mem _ hc,hk,hd⟩
    have hnone (noHead : ¬∃ a ∈ rows, leftKey a+rightKey b=target ∧ (decode a b).isSome) :
        ((scanExact leftKey rightKey decode target rows fuel decodeCharge rest).1=none) ↔
        ¬∃ a ∈ rows, ∃ c ∈ b::rest, leftKey a+rightKey c=target ∧ (decode a c).isSome := by
      rw [ih.2]
      apply not_congr
      constructor
      · rintro ⟨a,ha,c,hc,hk,hd⟩
        exact ⟨a,ha,c,List.mem_cons_of_mem _ hc,hk,hd⟩
      · rintro ⟨a,ha,c,hc,hk,hd⟩
        rcases List.mem_cons.mp hc with rfl | hc
        · exact (noHead ⟨a,ha,hk,hd⟩).elim
        · exact ⟨a,ha,c,hc,hk,hd⟩
    simp only [scanExact]
    cases he : hit.1 with
    | none =>
      change (exactLookup leftKey rows (target-rightKey b) fuel 0 rows.size).1=none at he
      exact ⟨htail,hnone (by
        rintro ⟨a,ha,hk,_⟩
        exact hh.2.mp he ⟨a,(full_window_iff _ _).mpr ha,by omega⟩)⟩
    | some a =>
      change (exactLookup leftKey rows (target-rightKey b) fuel 0 rows.size).1=some a at he
      obtain ⟨ham,hak⟩ := hh.1 a he
      have ha := (full_window_iff _ _).mp ham
      dsimp only
      cases hd : decode a b with
      | some w =>
        dsimp only
        constructor
        · intro v hv
          cases hv
          exact ⟨a,ha,b,by simp,by omega,hd⟩
        · simp only [reduceCtorEq, false_iff, not_not]
          exact ⟨a,ha,b,by simp,by omega,by simp [hd]⟩
      | none =>
        dsimp only
        exact ⟨htail,hnone (by
          rintro ⟨c,hc,hck,hcd⟩
          have hca : c=a := hu c hc a ha (by omega)
          simp [hca,hd] at hcd)⟩

/-- Sort exact left keys once and query them by binary search. The decode charge
accounts for the compatibility check and witness reconstruction on each hit. -/
def exactJoin {α β γ : Type} (leftKey : α → ℤ) (rightKey : β → ℤ)
    (decode : α → β → Option γ) (decodeCharge : ℕ) (target : ℤ)
    (left : List α) (right : List β) : Option γ × ℕ :=
  let count := left.length
  let depth := exactDepth count
  let sorted := exactSort leftKey depth left
  let scan := scanExact leftKey rightKey decode target sorted.1.toArray depth decodeCharge right
  (scan.1,2*count+sorted.2+scan.2)

theorem exact_join_visits {α β γ : Type} (leftKey : α → ℤ) (rightKey : β → ℤ)
    (decode : α → β → Option γ) (decodeCharge : ℕ) (target : ℤ)
    (left : List α) (right : List β) :
    let d := exactDepth left.length
    (exactJoin leftKey rightKey decode decodeCharge target left right).2 ≤
      (3*d+2)*left.length+(d+1+decodeCharge)*right.length := by
  simp only [exactJoin]
  have hs := exact_sort_visits leftKey (exactDepth left.length) left
  have hl := scan_exact_visits leftKey rightKey decode target
    (exactSort leftKey (exactDepth left.length) left).1.toArray (exactDepth left.length)
    decodeCharge right
  rw [Nat.add_mul]
  omega

theorem exact_join_spec {α β γ : Type} (leftKey : α → ℤ) (rightKey : β → ℤ)
    (decode : α → β → Option γ) (decodeCharge : ℕ) (target : ℤ)
    (left : List α) (right : List β)
    (hu : ∀ a ∈ left, ∀ b ∈ left, leftKey a=leftKey b → a=b) :
    let answer := (exactJoin leftKey rightKey decode decodeCharge target left right).1
    (∀ w, answer=some w → ∃ a ∈ left, ∃ b ∈ right, leftKey a+rightKey b=target ∧ decode a b=some w) ∧
    (answer=none ↔ ¬∃ a ∈ left, ∃ b ∈ right, leftKey a+rightKey b=target ∧ (decode a b).isSome) := by
  let d := exactDepth left.length
  let rows := (exactSort leftKey d left).1.toArray
  have hp := exact_sort_perm leftKey d left
  have hmem (a : α) : a∈rows ↔ a∈left := List.mem_toArray.trans hp.mem_iff
  have hsize : rows.size<2^d := by
    change (exactSort leftKey d left).1.length<2^d
    rw [hp.length_eq]
    exact exact_depth_fits _
  have h := scan_exact_spec leftKey rightKey decode target rows d decodeCharge right hsize
    (array_sorted_of_exact_sort leftKey left d (exact_depth_fits _).le)
    (fun a ha b hb => hu a ((hmem a).mp ha) b ((hmem b).mp hb))
  simpa only [exactJoin, hmem] using h

private theorem selected_weight_step (w : ℤ) (ws : List ℤ) (mask : ℕ) :
    selectedWeight (w::ws) mask=w*(mask%2:ℕ)+selectedWeight ws (mask/2) := by
  rw [selectedWeight]
  by_cases h : mask%2=1
  · simp [h]
  · simp [show mask%2=0 by omega]

private theorem selected_weight_head (w : ℤ) (ws : List ℤ) (mask digit : ℕ)
    (h : digit<2) :
    selectedWeight (w::ws) (2*mask+digit)=w*digit+selectedWeight ws mask := by
  rw [selected_weight_step, show (2*mask+digit)%2=digit by omega,
    show (2*mask+digit)/2=mask by omega]

private theorem signed_records_rows (w : ℤ) (ws : List ℤ) (cap : ℕ) :
    (signedRecords (w::ws) (cap+1)).1 =
      (signedRecords ws (cap+1)).1.map (signedHead 0 0 0) ++
        ((signedRecords ws cap).1.map (signedHead w 1 0) ++
          (signedRecords ws cap).1.map (signedHead (-w) 0 1)) := by
  simp only [signedRecords, map_visited, append_visited]

private theorem signed_weight_exact (weights : List ℤ) (cap : ℕ) (a : SignedRow)
    (ha : a ∈ (signedRecords weights cap).1) :
    a.1=selectedWeight weights a.2.1-selectedWeight weights a.2.2 := by
  induction weights generalizing cap a with
  | nil =>
    have he : a=(0,0,0) := by simpa [signedRecords] using ha
    simp [he,selectedWeight]
  | cons w ws ih =>
    cases cap with
    | zero =>
      have he : a=(0,0,0) := by simpa [signedRecords] using ha
      simp [he]
    | succ cap =>
      rw [signed_records_rows] at ha
      rcases List.mem_append.mp ha with h | h
      · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
        have hw := ih (cap+1) r hr
        simp only [signedHead, selected_weight_head _ _ _ _ (by decide : 0<2)]
        linarith
      · rcases List.mem_append.mp h with hp | hm
        · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
          have hw := ih cap r hr
          simp only [signedHead, selected_weight_head _ _ _ _ (by decide : 0<2),
            selected_weight_head _ _ _ _ (by decide : 1<2), Nat.cast_zero, Nat.cast_one]
          linarith
        · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
          have hw := ih cap r hr
          simp only [signedHead, selected_weight_head _ _ _ _ (by decide : 0<2),
            selected_weight_head _ _ _ _ (by decide : 1<2), Nat.cast_zero, Nat.cast_one]
          linarith

private theorem right_partial_mem (prefixWeights outside : List ℤ) (j : ℕ) (row : RightRow) :
    row∈(rightPartialRecords prefixWeights outside j).1 ↔
      ∃ a ∈ (signedRecords prefixWeights j).1, ∃ b ∈ (binaryRecords outside).1,
        (a.1+b.1,a.2.1,a.2.2,b.2)=row := by
  simp only [rightPartialRecords, cross_visited_rows, List.mem_flatMap, List.mem_map]

private theorem right_partial_weight (prefixWeights outside : List ℤ) (j : ℕ) (row : RightRow)
    (h : row∈(rightPartialRecords prefixWeights outside j).1) :
    row.2.2.2<2^outside.length ∧ row.1=selectedWeight prefixWeights row.2.1-
      selectedWeight prefixWeights row.2.2.1+selectedWeight outside row.2.2.2 := by
  obtain ⟨a,ha,⟨key,mask⟩,hb,rfl⟩ := (right_partial_mem _ _ _ _).mp h
  obtain ⟨hmask,hkey⟩ := (binary_records_correct outside key mask).mp hb
  exact ⟨hmask,by simp only; rw [signed_weight_exact _ _ _ ha,hkey]⟩

private def shiftedBit (x plus minus : ℕ) : ℤ := (x%2:ℕ)+(plus%2:ℕ)-(minus%2:ℕ)

/-- Apply signed prefix bits and preserve the unchanged high bits of the left mask. -/
def applySignedMask : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, x, _, _ => some x
  | width+1, x, plus, minus =>
    let digit := shiftedBit x plus minus
    if digit=0 ∨ digit=1 then
      (applySignedMask width (x/2) (plus/2) (minus/2)).map (fun z => 2*z+digit.toNat)
    else none

private def applySignedMaskCounted : ℕ → ℕ → ℕ → ℕ → Option ℕ × ℕ
  | 0, x, _, _ => (some x,1)
  | width+1, x, plus, minus =>
    let digit := shiftedBit x plus minus
    if digit=0 ∨ digit=1 then
      let tail := applySignedMaskCounted width (x/2) (plus/2) (minus/2)
      (tail.1.map (fun z => 2*z+digit.toNat),tail.2+1)
    else (none,1)

private theorem apply_signed_mask_counted (width x plus minus : ℕ) :
    (applySignedMaskCounted width x plus minus).1=applySignedMask width x plus minus ∧
      (applySignedMaskCounted width x plus minus).2≤width+1 := by
  induction width generalizing x plus minus with
  | zero => simp [applySignedMaskCounted, applySignedMask]
  | succ width ih =>
    by_cases h : shiftedBit x plus minus=0 ∨ shiftedBit x plus minus=1
    · obtain ⟨hr,hv⟩ := ih (x/2) (plus/2) (minus/2)
      simp [applySignedMaskCounted,applySignedMask,h,hr]
      omega
    · simp [applySignedMaskCounted,applySignedMask,h]

theorem apply_signed_mask_sound (prefixWeights outside : List ℤ) (x plus minus z : ℕ)
    (hx : x<2^(prefixWeights++outside).length)
    (h : applySignedMask prefixWeights.length x plus minus=some z) :
    z<2^(prefixWeights++outside).length ∧
    selectedWeight (prefixWeights++outside) z=selectedWeight (prefixWeights++outside) x+
      selectedWeight prefixWeights plus-selectedWeight prefixWeights minus := by
  induction prefixWeights generalizing x plus minus z with
  | nil =>
    have he : x=z := by simpa [applySignedMask] using h
    subst z
    simpa [selectedWeight] using hx
  | cons w ws ih =>
    let digit := shiftedBit x plus minus
    have hd : digit=0 ∨ digit=1 := by
      by_contra hn
      simp [List.length_cons, applySignedMask,show ¬(shiftedBit x plus minus=0 ∨
        shiftedBit x plus minus=1) from hn] at h
    have hdint : (digit.toNat:ℤ)=digit := by rcases hd with h | h <;> simp [h]
    have hdlt : digit.toNat<2 := by rcases hd with h | h <;> simp [h]
    have he : ∃ tail, applySignedMask ws.length (x/2) (plus/2) (minus/2)=some tail ∧
        2*tail+digit.toNat=z := by
      simpa only [List.length_cons, applySignedMask, if_pos (show shiftedBit x plus minus=0 ∨
        shiftedBit x plus minus=1 from hd), Option.map_eq_some_iff] using h
    obtain ⟨tail,ht,rfl⟩ := he
    simp only [List.cons_append, List.length_cons, pow_succ] at hx ⊢
    have ht' : x/2<2^(ws++outside).length := by omega
    obtain ⟨htBound,htWeight⟩ := ih _ _ _ _ ht' ht
    refine ⟨by omega,?_⟩
    rw [selected_weight_head _ _ _ _ hdlt, selected_weight_step w (ws++outside),
      selected_weight_step w ws plus, selected_weight_step w ws minus, hdint, htWeight]
    unfold digit shiftedBit
    ring

private def deltaRow : List ℤ → ℕ → ℕ → SignedRow
  | [], _, _ => (0,0,0)
  | w::ws, x, z =>
    let tail := deltaRow ws (x/2) (z/2)
    if x%2=z%2 then signedHead 0 0 0 tail
    else if z%2=1 then signedHead w 1 0 tail
    else signedHead (-w) 0 1 tail

private theorem delta_row_mem (weights : List ℤ) (x z cap : ℕ)
    (h : signedRank weights.length (deltaRow weights x z)≤cap) :
    deltaRow weights x z∈(signedRecords weights cap).1 := by
  induction weights generalizing x z cap with
  | nil => simp [deltaRow,signedRecords]
  | cons w ws ih =>
    by_cases he : x%2=z%2
    · simp only [List.length_cons,deltaRow,if_pos he,
        signed_head_rank _ _ _ _ _ (by decide : 0<2) (by decide : 0<2),
        Nat.add_zero, Nat.zero_add] at h
      have ht := ih (x/2) (z/2) cap h
      simp only [deltaRow,if_pos he]
      cases cap with
      | zero =>
        have ht' : deltaRow ws (x/2) (z/2)=(0,0,0) := by
          cases ws <;> simpa [signedRecords] using ht
        simp [signedRecords,signedHead,ht']
      | succ cap =>
        rw [signed_records_rows]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨_,ht,rfl⟩)
    · by_cases hbit : z%2=1
      · simp only [List.length_cons,deltaRow,if_neg he,if_pos hbit,
          signed_head_rank _ _ _ _ _ (by decide : 1<2) (by decide : 0<2),
          Nat.add_zero] at h
        cases cap with
        | zero => omega
        | succ cap =>
          simp only [deltaRow,if_neg he,if_pos hbit,signed_records_rows]
          exact List.mem_append_right _ (List.mem_append_left _
            (List.mem_map.mpr ⟨_,ih _ _ _ (by omega),rfl⟩))
      · simp only [List.length_cons,deltaRow,if_neg he,if_neg hbit,
          signed_head_rank _ _ _ _ _ (by decide : 0<2) (by decide : 1<2),
          Nat.zero_add] at h
        cases cap with
        | zero => omega
        | succ cap =>
          simp only [deltaRow,if_neg he,if_neg hbit,signed_records_rows]
          exact List.mem_append_right _ (List.mem_append_right _
            (List.mem_map.mpr ⟨_,ih _ _ _ (by omega),rfl⟩))

private theorem apply_delta_row (weights : List ℤ) (x z : ℕ)
    (h : x/2^weights.length=z/2^weights.length) :
    applySignedMask weights.length x (deltaRow weights x z).2.1 (deltaRow weights x z).2.2=some z := by
  induction weights generalizing x z with
  | nil => simpa [applySignedMask] using congrArg some (by simpa using h : x=z)
  | cons w ws ih =>
    have ht : x/2/2^ws.length=z/2/2^ws.length := by
      simpa only [List.length_cons, pow_succ', Nat.div_div_eq_div_mul] using h
    let tail := deltaRow ws (x/2) (z/2)
    have hr : applySignedMask ws.length (x/2) tail.2.1 tail.2.2=some (z/2) := ih _ _ ht
    have hstep (ps ms : ℕ) (hp : ps<2) (hm : ms<2)
        (hb : ((x%2:ℕ):ℤ)+ps-ms=(z%2:ℕ)) :
        applySignedMask (ws.length+1) x (2*tail.2.1+ps) (2*tail.2.2+ms)=some z := by
      simp only [applySignedMask, shiftedBit, show (2*tail.2.1+ps)%2=ps by omega,
        show (2*tail.2.2+ms)%2=ms by omega, show (2*tail.2.1+ps)/2=tail.2.1 by omega,
        show (2*tail.2.2+ms)/2=tail.2.2 by omega, hb]
      have hz : ((z%2:ℕ):ℤ)=0 ∨ ((z%2:ℕ):ℤ)=1 := by omega
      rw [if_pos hz, hr]
      simp only [Option.map_some, Int.toNat_natCast, Option.some.injEq]
      omega
    by_cases he : x%2=z%2
    · simpa only [List.length_cons,deltaRow,if_pos he,signedHead] using
        hstep 0 0 (by decide) (by decide) (by omega)
    · by_cases hbit : z%2=1
      · simpa only [List.length_cons,deltaRow,if_neg he,if_pos hbit,signedHead] using
          hstep 1 0 (by decide) (by decide) (by omega)
      · simpa only [List.length_cons,deltaRow,if_neg he,if_neg hbit,signedHead] using
          hstep 0 1 (by decide) (by decide) (by omega)

/-- The layout needed to reconstruct the two signed prefixes. Each left mask
starts with its prefix bits followed by its left outside bits. -/
structure ExactSplit where
  outerPrefix : List ℤ
  innerPrefix : List ℤ
  leftOuterOutside : List ℤ
  leftInnerOutside : List ℤ
  rightOuterOutside : List ℤ
  rightInnerOutside : List ℤ

def ExactSplit.bucket (split : ExactSplit) : BucketSplit :=
  ⟨split.outerPrefix++split.leftOuterOutside,split.innerPrefix++split.leftInnerOutside,
    split.outerPrefix,split.rightOuterOutside,split.innerPrefix,split.rightInnerOutside⟩

structure ExactWitness where
  outerLeft : ℕ
  innerLeft : ℕ
  outerRight : ℕ
  innerRight : ℕ
  deriving DecidableEq

def ValidExactWitness (s : ExactSplit) (w : ExactWitness) : Prop :=
  w.outerLeft<2^s.bucket.leftOuter.length ∧ w.innerLeft<2^s.bucket.leftInner.length ∧
  w.outerRight<2^s.rightOuterOutside.length ∧ w.innerRight<2^s.rightInnerOutside.length

def ExactWitness.weight (s : ExactSplit) (w : ExactWitness) : ℤ :=
  selectedWeight s.bucket.leftOuter w.outerLeft+selectedWeight s.bucket.leftInner w.innerLeft+
    selectedWeight s.rightOuterOutside w.outerRight+selectedWeight s.rightInnerOutside w.innerRight

def ExactDistinct (s : ExactSplit) : Prop :=
  ∀ a b, ValidExactWitness s a → ValidExactWitness s b → ExactWitness.weight s a=ExactWitness.weight s b → a=b

private abbrev LeftPair := (ℤ × ℕ) × (ℤ × ℕ)
private abbrev RightPair := RightRow × RightRow

private def leftExactKey (a : LeftPair) : ℤ := a.1.1+a.2.1
private def rightExactKey (b : RightPair) : ℤ := b.1.1+b.2.1

private def decodeExactPairCounted (s : ExactSplit) (a : LeftPair) (b : RightPair) :
    Option ExactWitness × ℕ :=
  let x := applySignedMaskCounted s.outerPrefix.length a.1.2 b.1.2.1 b.1.2.2.1
  match x.1 with
  | none => (none,x.2)
  | some z =>
    let y := applySignedMaskCounted s.innerPrefix.length a.2.2 b.2.2.1 b.2.2.2.1
    (y.1.map (fun v => ⟨z,v,b.1.2.2.2,b.2.2.2.2⟩),x.2+y.2+1)

private def decodeExactPair (s : ExactSplit) (a : LeftPair) (b : RightPair) : Option ExactWitness :=
  (decodeExactPairCounted s a b).1

private def decodeExactCharge (s : ExactSplit) : ℕ := s.outerPrefix.length+s.innerPrefix.length+3

private theorem decode_exact_pair_spec (s : ExactSplit) (a : LeftPair) (b : RightPair) :
    decodeExactPair s a b=(do
      let x ← applySignedMask s.outerPrefix.length a.1.2 b.1.2.1 b.1.2.2.1
      let y ← applySignedMask s.innerPrefix.length a.2.2 b.2.2.1 b.2.2.2.1
      pure ⟨x,y,b.1.2.2.2,b.2.2.2.2⟩) ∧
    (decodeExactPairCounted s a b).2≤decodeExactCharge s := by
  obtain ⟨hx,hvx⟩ := apply_signed_mask_counted s.outerPrefix.length a.1.2 b.1.2.1 b.1.2.2.1
  obtain ⟨hy,hvy⟩ := apply_signed_mask_counted s.innerPrefix.length a.2.2 b.2.2.1 b.2.2.2.1
  simp only [decodeExactPair,decodeExactPairCounted,hx,hy,decodeExactCharge]
  cases applySignedMask s.outerPrefix.length a.1.2 b.1.2.1 b.1.2.2.1 <;>
    cases applySignedMask s.innerPrefix.length a.2.2 b.2.2.1 b.2.2.2.1 <;>
    simp <;> omega

def solvePackedExact {p : ℕ} [NeZero p] (s : ExactSplit) (j : ℕ)
    (target : ℤ) (cover : List (Fin p)) : Option ExactWitness × ℕ :=
  let run := runPackedBuckets s.bucket j (finiteResidue target) cover
  exactJoin leftExactKey rightExactKey (decodeExactPair s) (decodeExactCharge s) target
    run.result.left.1 run.result.right.1

/-- The translate-cover condition stated in the masks used by the executable.
The two left outside masks are fixed while exactly j prefix bits change. -/
def ExactMaskCover {p : ℕ} [NeZero p] (s : ExactSplit) (j : ℕ) (cover : List (Fin p)) : Prop :=
  ∀ z y, z<2^s.bucket.leftOuter.length → y<2^s.bucket.leftInner.length →
    ∀ shift : Fin p, ∃ x v,
      x<2^s.bucket.leftOuter.length ∧ v<2^s.bucket.leftInner.length ∧
      x/2^s.outerPrefix.length=z/2^s.outerPrefix.length ∧
      v/2^s.innerPrefix.length=y/2^s.innerPrefix.length ∧
      signedRank s.outerPrefix.length (deltaRow s.outerPrefix x z)+
        signedRank s.innerPrefix.length (deltaRow s.innerPrefix v y)=j ∧
      finiteResidue (selectedWeight s.bucket.leftOuter x+selectedWeight s.bucket.leftInner v)+shift ∈ cover

/-- A translate cover on the two prefix masks alone. The outside contribution can
be absorbed into the shift, as proved by exact_mask_cover_of_prefix. -/
def PrefixMaskCover {p : ℕ} [NeZero p] (s : ExactSplit) (j : ℕ) (cover : List (Fin p)) : Prop :=
  ∀ z y, z<2^s.outerPrefix.length → y<2^s.innerPrefix.length →
    ∀ shift : Fin p, ∃ x v,
      x<2^s.outerPrefix.length ∧ v<2^s.innerPrefix.length ∧
      signedRank s.outerPrefix.length (deltaRow s.outerPrefix x z)+
        signedRank s.innerPrefix.length (deltaRow s.innerPrefix v y)=j ∧
      finiteResidue (selectedWeight s.outerPrefix x+selectedWeight s.innerPrefix v)+shift ∈ cover

private theorem mask_concat_step (length small big : ℕ) :
    (small+2^(length+1)*big)%2=small%2 ∧
    (small+2^(length+1)*big)/2=small/2+2^length*big := by
  rw [pow_succ',Nat.mul_assoc,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by decide)]
  exact ⟨rfl,rfl⟩

private theorem mask_concat_weight (prefixWeights outside : List ℤ) (lo hi : ℕ)
    (h : lo<2^prefixWeights.length) :
    selectedWeight (prefixWeights++outside) (lo+2^prefixWeights.length*hi)=
      selectedWeight prefixWeights lo+selectedWeight outside hi := by
  induction prefixWeights generalizing lo with
  | nil =>
    have he : lo=0 := by simpa using h
    simp [he,selectedWeight]
  | cons w ws ih =>
    simp only [List.cons_append,List.length_cons,selected_weight_step]
    obtain ⟨hmod,hdiv⟩ := mask_concat_step ws.length lo hi
    rw [hmod,hdiv,ih (lo/2) (by simp only [List.length_cons,pow_succ] at h; omega)]
    ring

private theorem mask_concat_delta (weights : List ℤ) (x z a b : ℕ) :
    deltaRow weights (x+2^weights.length*a) (z+2^weights.length*b)=deltaRow weights x z := by
  induction weights generalizing x z with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨hx₀,hx₁⟩ := mask_concat_step ws.length x a
    obtain ⟨hz₀,hz₁⟩ := mask_concat_step ws.length z b
    simp only [deltaRow,List.length_cons,hx₀,hx₁,hz₀,hz₁,ih]

private theorem mask_concat_lt (n k lo hi : ℕ) (hl : lo<2^n) (hh : hi<2^k) :
    lo+2^n*hi<2^(n+k) := by
  rw [pow_add]
  calc
    _ < 2^n+2^n*hi := Nat.add_lt_add_right hl _
    _ = 2^n*(hi+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

private theorem mask_concat_div (n lo hi : ℕ) (h : lo<2^n) :
    (lo+2^n*hi)/2^n=hi := by
  rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt h,Nat.zero_add]

private theorem finite_residue_add {p : ℕ} [NeZero p] (a b : ℤ) :
    (finiteResidue (a+b):Fin p)=finiteResidue a+finiteResidue b := by
  apply Fin.ext
  exact integer_residue_add (NeZero.pos p) a b

theorem exact_mask_cover_of_prefix {p : ℕ} [NeZero p] (s : ExactSplit) (j : ℕ)
    (cover : List (Fin p)) (h : PrefixMaskCover s j cover) : ExactMaskCover s j cover := by
  intro z y hz hy shift
  let n := s.outerPrefix.length
  let k := s.innerPrefix.length
  let a := z/2^n
  let b := y/2^k
  let z₀ := z%2^n
  let y₀ := y%2^k
  have hz₀ : z₀<2^n := Nat.mod_lt _ (by positivity)
  have hy₀ : y₀<2^k := Nat.mod_lt _ (by positivity)
  have ha : a<2^s.leftOuterOutside.length := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    simpa [a,n,ExactSplit.bucket,List.length_append,pow_add,Nat.mul_comm] using hz
  have hb : b<2^s.leftInnerOutside.length := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    simpa [b,k,ExactSplit.bucket,List.length_append,pow_add,Nat.mul_comm] using hy
  let out := selectedWeight s.leftOuterOutside a+selectedWeight s.leftInnerOutside b
  obtain ⟨x,v,hx,hv,hr,hr'⟩ := h z₀ y₀ hz₀ hy₀ (finiteResidue out+shift)
  let X := x+2^n*a
  let V := v+2^k*b
  have hdec₀ : z₀+2^n*a=z := Nat.mod_add_div z (2^n)
  have hdec₁ : y₀+2^k*b=y := Nat.mod_add_div y (2^k)
  have hδ₀ : deltaRow s.outerPrefix X z=deltaRow s.outerPrefix x z₀ := by
    have he := mask_concat_delta s.outerPrefix x z₀ a a
    change deltaRow s.outerPrefix X (z₀+2^n*a)=_ at he
    simpa only [hdec₀] using he
  have hδ₁ : deltaRow s.innerPrefix V y=deltaRow s.innerPrefix v y₀ := by
    have he := mask_concat_delta s.innerPrefix v y₀ b b
    change deltaRow s.innerPrefix V (y₀+2^k*b)=_ at he
    simpa only [hdec₁] using he
  refine ⟨X,V,?_,?_,mask_concat_div n x a hx,mask_concat_div k v b hv,?_,?_⟩
  · simpa only [ExactSplit.bucket,List.length_append] using mask_concat_lt n _ x a hx ha
  · simpa only [ExactSplit.bucket,List.length_append] using mask_concat_lt k _ v b hv hb
  · rwa [hδ₀,hδ₁]
  · change finiteResidue (selectedWeight (s.outerPrefix++s.leftOuterOutside) X+
      selectedWeight (s.innerPrefix++s.leftInnerOutside) V)+shift∈cover
    have hX := mask_concat_weight s.outerPrefix s.leftOuterOutside x a hx
    have hV := mask_concat_weight s.innerPrefix s.leftInnerOutside v b hv
    change selectedWeight _ X=_ at hX
    change selectedWeight _ V=_ at hV
    rw [hX,hV]
    simp only [out,finite_residue_add] at hr' ⊢
    convert hr' using 1
    abel

private def maskFunction : (width : ℕ) → ℕ → Fin width → Bool
  | 0, _ => Fin.elim0
  | width+1, x => Fin.cons (decide (x%2=1)) (maskFunction width (x/2))

private def functionMask : (width : ℕ) → (Fin width → Bool) → ℕ
  | 0, _ => 0
  | width+1, f => 2*functionMask width (fun i => f i.succ)+(f 0).toNat

private theorem function_mask_bounds (width : ℕ) (f : Fin width → Bool) :
    functionMask width f<2^width := by
  induction width with
  | zero => simp [functionMask]
  | succ width ih =>
    have h := ih (fun i => f i.succ)
    have hb : (f 0).toNat<2 := Bool.toNat_lt _
    simp only [functionMask,pow_succ]
    omega

private theorem mask_function_encode (width : ℕ) (f : Fin width → Bool) :
    maskFunction width (functionMask width f)=f := by
  induction width with
  | zero => funext i; exact i.elim0
  | succ width ih =>
    let tail := functionMask width (fun i => f i.succ)
    have hb : (f 0).toNat<2 := Bool.toNat_lt _
    simp only [functionMask,maskFunction]
    change Fin.cons (decide ((2*tail+(f 0).toNat)%2=1))
      (maskFunction width ((2*tail+(f 0).toNat)/2))=f
    rw [show (2*tail+(f 0).toNat)%2=(f 0).toNat by omega,
      show (2*tail+(f 0).toNat)/2=tail by omega]
    have hbit : decide ((f 0).toNat=1)=f 0 := by cases f 0 <;> rfl
    rw [hbit, ih (fun i => f i.succ)]
    exact Fin.cons_self_tail f

private theorem weight_mask_function (weights : List ℤ) (x : ℕ) :
    weight (fun i : Fin weights.length => weights[i]) (maskFunction weights.length x)=
      selectedWeight weights x := by
  induction weights generalizing x with
  | nil => simp [weight,score,selectedWeight]
  | cons w ws ih =>
    unfold weight score
    simp only [List.length_cons,Fin.sum_univ_succ,maskFunction,Function.comp_apply,
      Fin.cons_zero,Fin.cons_succ,selectedWeight]
    change w*bit (decide (x%2=1)) + (∑ i : Fin ws.length, ws[i]*bit (maskFunction ws.length (x/2) i)) =
      (if x%2=1 then w else 0)+selectedWeight ws (x/2)
    rw [show (∑ i : Fin ws.length, ws[i]*bit (maskFunction ws.length (x/2) i)) =
        selectedWeight ws (x/2) from ih _]
    by_cases h : x%2=1 <;> simp [h,bit]

private theorem changes_card_indicator {ι : Type*} [Fintype ι] (z x : ι → Bool) :
    (changes z x).card=∑ i, if z i=x i then 0 else 1 := by
  rw [changes,Finset.card_eq_sum_ones,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : z i=x i <;> simp [h]

private theorem rank_delta_indicator (weights : List ℤ) (x z : ℕ) :
    signedRank weights.length (deltaRow weights x z)=
      ∑ i : Fin weights.length, if maskFunction weights.length z i=maskFunction weights.length x i
        then 0 else 1 := by
  induction weights generalizing x z with
  | nil => simp [signedRank,signedMaskRank]
  | cons w ws ih =>
    simp only [List.length_cons,Fin.sum_univ_succ,maskFunction,Fin.cons_zero,Fin.cons_succ]
    have hbit : (decide (z%2=1)=decide (x%2=1)) ↔ x%2=z%2 := by
      by_cases hx : x%2=1 <;> by_cases hz : z%2=1 <;> simp [hx,hz] <;> omega
    rw [if_congr hbit rfl rfl]
    by_cases he : x%2=z%2
    · simp only [deltaRow,if_pos he,signed_head_rank _ _ _ _ _ (by decide : 0<2)
        (by decide : 0<2),Nat.zero_add,ih]
    · simp only [deltaRow,if_neg he,← ih]
      by_cases h : z%2=1
      · simp only [if_pos h,signed_head_rank _ _ _ _ _ (by decide : 1<2) (by decide : 0<2),
          Nat.add_zero]
      · simp only [if_neg h,signed_head_rank _ _ _ _ _ (by decide : 0<2) (by decide : 1<2),
          Nat.zero_add]

private theorem finite_residue_zmod {p : ℕ} [NeZero p] (v : ℤ) :
    ZMod.finEquiv p (finiteResidue v)=(v:ZMod p) := by
  apply ZMod.val_injective p
  have hval (r : Fin p) : (ZMod.finEquiv p r).val=r.val := by
    cases p with
    | zero => exact r.elim0
    | succ p => rfl
  rw [hval]
  apply Int.ofNat_inj.mp
  rw [ZMod.val_intCast]
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast NeZero.ne p))

/-- Interpret the original Hamming-sphere cover on the two executable prefix halves. -/
theorem prefix_mask_cover_of_covers {p : ℕ} [NeZero p] (s : ExactSplit) (j : ℕ)
    (cover : List (Fin p))
    (hc : Covers (Sum.elim
      (fun i : Fin s.outerPrefix.length => s.outerPrefix[i])
      (fun i : Fin s.innerPrefix.length => s.innerPrefix[i]))
      j p (cover.map (ZMod.finEquiv p)).toFinset) : PrefixMaskCover s j cover := by
  classical
  intro z y _ _ shift
  let center := Sum.elim (maskFunction s.outerPrefix.length z) (maskFunction s.innerPrefix.length y)
  obtain ⟨f,hf,hres⟩ := hc center (ZMod.finEquiv p shift)
  let x := functionMask s.outerPrefix.length (f ∘ Sum.inl)
  let v := functionMask s.innerPrefix.length (f ∘ Sum.inr)
  have houter := mask_function_encode s.outerPrefix.length (f ∘ Sum.inl)
  have hinner := mask_function_encode s.innerPrefix.length (f ∘ Sum.inr)
  change maskFunction s.outerPrefix.length x=_ at houter
  change maskFunction s.innerPrefix.length v=_ at hinner
  refine ⟨x,v,function_mask_bounds _ _,function_mask_bounds _ _,?_,?_⟩
  · simp only [changes_card_indicator,Fintype.sum_sum_type,center,Sum.elim_inl,Sum.elim_inr] at hf
    rw [rank_delta_indicator,rank_delta_indicator,houter,hinner]
    exact hf
  · have hx := weight_mask_function s.outerPrefix x
    have hv := weight_mask_function s.innerPrefix v
    rw [houter] at hx
    rw [hinner] at hv
    have hweight :
        weight (Sum.elim (fun i : Fin s.outerPrefix.length => s.outerPrefix[i])
          (fun i : Fin s.innerPrefix.length => s.innerPrefix[i])) f =
          selectedWeight s.outerPrefix x+selectedWeight s.innerPrefix v := by
      rw [← hx,← hv]
      simp [weight,score,Fintype.sum_sum_type,Function.comp_def]
    rw [hweight,← finite_residue_zmod,← map_add] at hres
    obtain ⟨r,hr,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hres)
    exact (ZMod.finEquiv p).injective he ▸ hr

private theorem function_mask_decode (width x : ℕ) (h : x<2^width) :
    functionMask width (maskFunction width x)=x := by
  induction width generalizing x with
  | zero =>
    simp only [pow_zero] at h
    simp [functionMask,show x=0 by omega]
  | succ width ih =>
    have ht : x/2<2^width := by rw [pow_succ] at h; omega
    simp only [functionMask,maskFunction,Fin.cons_zero,Fin.cons_succ,ih _ ht]
    have hb : (decide (x%2=1)).toNat=x%2 := by
      by_cases he : x%2=1
      · simp [he]
      · simp [show x%2=0 by omega]
    rw [hb]
    omega

def ExactSplit.weights (s : ExactSplit) :
    (Sum (Sum (Fin s.bucket.leftOuter.length) (Fin s.bucket.leftInner.length))
      (Sum (Fin s.rightOuterOutside.length) (Fin s.rightInnerOutside.length))) → ℤ :=
  Sum.elim (Sum.elim (fun i => s.bucket.leftOuter[i]) (fun i => s.bucket.leftInner[i]))
    (Sum.elim (fun i => s.rightOuterOutside[i]) (fun i => s.rightInnerOutside[i]))

private def witnessFunction (s : ExactSplit) (w : ExactWitness) :
    (Sum (Sum (Fin s.bucket.leftOuter.length) (Fin s.bucket.leftInner.length))
      (Sum (Fin s.rightOuterOutside.length) (Fin s.rightInnerOutside.length))) → Bool :=
  Sum.elim (Sum.elim (maskFunction _ w.outerLeft) (maskFunction _ w.innerLeft))
    (Sum.elim (maskFunction _ w.outerRight) (maskFunction _ w.innerRight))

private theorem witness_function_weight (s : ExactSplit) (w : ExactWitness) :
    weight s.weights (witnessFunction s w)=w.weight s := by
  simp only [ExactSplit.weights,witnessFunction,ExactWitness.weight,weight,score,
    Fintype.sum_sum_type,Function.comp_apply,Sum.elim_inl,Sum.elim_inr]
  have h₁ := weight_mask_function s.bucket.leftOuter w.outerLeft
  have h₂ := weight_mask_function s.bucket.leftInner w.innerLeft
  have h₃ := weight_mask_function s.rightOuterOutside w.outerRight
  have h₄ := weight_mask_function s.rightInnerOutside w.innerRight
  simp only [weight,score,Function.comp_apply] at h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]
  ring

theorem exact_distinct_of_distinct (s : ExactSplit) (h : Distinct s.weights) : ExactDistinct s := by
  intro a b ha hb he
  have hf : witnessFunction s a=witnessFunction s b :=
    h ((witness_function_weight s a).trans (he.trans (witness_function_weight s b).symm))
  have reconstruct (n x y : ℕ) (hx : x<2^n) (hy : y<2^n)
      (hxy : maskFunction n x=maskFunction n y) : x=y := by
    simpa only [function_mask_decode _ _ hx,function_mask_decode _ _ hy] using
      congrArg (functionMask n) hxy
  have h₀ : a.outerLeft=b.outerLeft := reconstruct _ _ _ ha.1 hb.1
    (funext fun i => congrFun hf (.inl (.inl i)))
  have h₁ : a.innerLeft=b.innerLeft := reconstruct _ _ _ ha.2.1 hb.2.1
    (funext fun i => congrFun hf (.inl (.inr i)))
  have h₂ : a.outerRight=b.outerRight := reconstruct _ _ _ ha.2.2.1 hb.2.2.1
    (funext fun i => congrFun hf (.inr (.inl i)))
  have h₃ : a.innerRight=b.innerRight := reconstruct _ _ _ ha.2.2.2 hb.2.2.2
    (funext fun i => congrFun hf (.inr (.inr i)))
  cases a
  cases b
  simp_all

private theorem mem_filtered_pairs {α β γ : Type} (outer : List α) (inner : List β)
    (allowed : List γ) (keep : α → β → γ → Bool) (a : α) (b : β) :
    (a,b)∈outer.flatMap (fun x => allowed.flatMap (fun r =>
      (inner.filter (fun y => keep x y r)).map (fun y => (x,y)))) ↔
      a∈outer ∧ b∈inner ∧ ∃ r∈allowed, keep a b r := by
  constructor
  · intro h
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp h
    obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp h
    obtain ⟨y,hy,he⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨hx,(List.mem_filter.mp hy).1,r,hr,(List.mem_filter.mp hy).2⟩
  · rintro ⟨ha,hb,r,hr,hkeep⟩
    exact List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr
      ⟨r,hr,List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨hb,hkeep⟩,rfl⟩⟩⟩

private theorem allowed_values_lt {p : ℕ} (allowed : List (Fin p)) :
    ∀ r∈allowed.map Fin.val, r<p := by
  intro r hr
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hr
  exact u.isLt

private theorem binary_join_mem_exact {p : ℕ} [NeZero p] (s : ExactSplit)
    (allowed : List (Fin p)) (a : LeftPair) :
    a∈(binaryResidueBucketJoin p (binaryRecords s.bucket.leftOuter).1
      (binaryRecords s.bucket.leftInner).1 (allowed.map Fin.val)).1 ↔
    a.1∈(binaryRecords s.bucket.leftOuter).1 ∧ a.2∈(binaryRecords s.bucket.leftInner).1 ∧
      (finiteResidue (leftExactKey a):Fin p)∈allowed := by
  cases a with
  | mk a b =>
    rw [binary_residue_bucket_join_rows _ _ _ _ (NeZero.pos p) (allowed_values_lt allowed),
      mem_filtered_pairs]
    simp only [leftExactKey, beq_iff_eq]
    constructor
    · rintro ⟨ha,hb,r,hr,he⟩
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
      have hfin : (finiteResidue (a.1+b.1):Fin p)=u := Fin.ext he
      exact ⟨ha,hb,hfin.symm ▸ hu⟩
    · rintro ⟨ha,hb,hr⟩
      exact ⟨ha,hb,integerResidue p (a.1+b.1),List.mem_map.mpr ⟨_,hr,rfl⟩,rfl⟩

private theorem signed_join_mem_exact {p : ℕ} [NeZero p] (s : ExactSplit) (j : ℕ)
    (allowed : List (Fin p)) (b : RightPair) :
    b∈(signedResidueBucketJoin p j s.outerPrefix.length s.innerPrefix.length
      (rightPartialRecords s.outerPrefix s.rightOuterOutside j).1
      (rightPartialRecords s.innerPrefix s.rightInnerOutside j).1 (allowed.map Fin.val)).1 ↔
    b.1∈(rightPartialRecords s.outerPrefix s.rightOuterOutside j).1 ∧
    b.2∈(rightPartialRecords s.innerPrefix s.rightInnerOutside j).1 ∧
    rightRank s.outerPrefix.length b.1+rightRank s.innerPrefix.length b.2=j ∧
      (finiteResidue (rightExactKey b):Fin p)∈allowed := by
  cases b with
  | mk a b =>
    rw [signed_residue_bucket_join_rows _ _ _ _ _ _ _ (NeZero.pos p) (allowed_values_lt allowed),
      mem_filtered_pairs]
    simp only [rightRank, rightExactKey, decide_eq_true_eq]
    constructor
    · rintro ⟨ha,hb,r,hr,hk,he⟩
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
      have hfin : (finiteResidue (a.1+b.1):Fin p)=u := Fin.ext he
      exact ⟨ha,hb,hk,hfin.symm ▸ hu⟩
    · rintro ⟨ha,hb,hk,hr⟩
      exact ⟨ha,hb,integerResidue p (a.1+b.1),List.mem_map.mpr ⟨_,hr,rfl⟩,hk,rfl⟩

private theorem decode_exact_sound (s : ExactSplit) (j : ℕ) (a : LeftPair) (b : RightPair)
    (ha : a.1∈(binaryRecords s.bucket.leftOuter).1 ∧ a.2∈(binaryRecords s.bucket.leftInner).1)
    (hb : b.1∈(rightPartialRecords s.outerPrefix s.rightOuterOutside j).1 ∧
      b.2∈(rightPartialRecords s.innerPrefix s.rightInnerOutside j).1)
    (w : ExactWitness) (hd : decodeExactPair s a b=some w) :
    ValidExactWitness s w ∧ w.weight s=leftExactKey a+rightExactKey b := by
  obtain ⟨ha₁,hk₁⟩ := (binary_records_correct s.bucket.leftOuter a.1.1 a.1.2).mp ha.1
  obtain ⟨ha₂,hk₂⟩ := (binary_records_correct s.bucket.leftInner a.2.1 a.2.2).mp ha.2
  obtain ⟨hb₁,hs₁⟩ := right_partial_weight _ _ _ _ hb.1
  obtain ⟨hb₂,hs₂⟩ := right_partial_weight _ _ _ _ hb.2
  rw [(decode_exact_pair_spec s a b).1] at hd
  cases hx : applySignedMask s.outerPrefix.length a.1.2 b.1.2.1 b.1.2.2.1 with
  | none => simp [hx] at hd
  | some x =>
    cases hy : applySignedMask s.innerPrefix.length a.2.2 b.2.2.1 b.2.2.2.1 with
    | none => simp [hx,hy] at hd
    | some y =>
      have he : (⟨x,y,b.1.2.2.2,b.2.2.2.2⟩:ExactWitness)=w := by
        simpa [hx,hy] using hd
      subst w
      obtain ⟨hx₁,hx₂⟩ := apply_signed_mask_sound s.outerPrefix s.leftOuterOutside _ _ _ _ ha₁ hx
      obtain ⟨hy₁,hy₂⟩ := apply_signed_mask_sound s.innerPrefix s.leftInnerOutside _ _ _ _ ha₂ hy
      refine ⟨⟨hx₁,hy₁,hb₁,hb₂⟩,?_⟩
      unfold ExactWitness.weight leftExactKey rightExactKey
      simp only [ExactSplit.bucket] at hk₁ hk₂ ⊢
      linarith

private theorem kept_left_keys_unique {p : ℕ} [NeZero p] (s : ExactSplit)
    (h : ExactDistinct s) (allowed : List (Fin p))
    (a b : LeftPair)
    (ha : a∈(binaryResidueBucketJoin p (binaryRecords s.bucket.leftOuter).1
      (binaryRecords s.bucket.leftInner).1 (allowed.map Fin.val)).1)
    (hb : b∈(binaryResidueBucketJoin p (binaryRecords s.bucket.leftOuter).1
      (binaryRecords s.bucket.leftInner).1 (allowed.map Fin.val)).1)
    (he : leftExactKey a=leftExactKey b) : a=b := by
  obtain ⟨ha₀,ha₁,_⟩ := (binary_join_mem_exact s allowed a).mp ha
  obtain ⟨hb₀,hb₁,_⟩ := (binary_join_mem_exact s allowed b).mp hb
  obtain ⟨ha₀,haK₀⟩ := (binary_records_correct _ _ _).mp ha₀
  obtain ⟨ha₁,haK₁⟩ := (binary_records_correct _ _ _).mp ha₁
  obtain ⟨hb₀,hbK₀⟩ := (binary_records_correct _ _ _).mp hb₀
  obtain ⟨hb₁,hbK₁⟩ := (binary_records_correct _ _ _).mp hb₁
  have hw := h ⟨a.1.2,a.2.2,0,0⟩ ⟨b.1.2,b.2.2,0,0⟩
    ⟨ha₀,ha₁,by positivity,by positivity⟩ ⟨hb₀,hb₁,by positivity,by positivity⟩
    (by unfold ExactWitness.weight; unfold leftExactKey at he; simp only; linarith)
  have h0 : a.1.2=b.1.2 := congrArg ExactWitness.outerLeft hw
  have h1 : a.2.2=b.2.2 := congrArg ExactWitness.innerLeft hw
  exact Prod.ext (Prod.ext (by rw [haK₀,hbK₀,h0]) h0) (Prod.ext (by rw [haK₁,hbK₁,h1]) h1)

private theorem packed_left_mem {p : ℕ} [NeZero p] (s : ExactSplit) (j : ℕ)
    (target : Fin p) (cover : List (Fin p)) (a : LeftPair) :
    let run := runPackedBuckets s.bucket j target cover
    a∈run.result.left.1 ↔
      a.1∈(binaryRecords s.bucket.leftOuter).1 ∧ a.2∈(binaryRecords s.bucket.leftInner).1 ∧
        finiteResidue (leftExactKey a)∈cover.map (· +run.result.shift) := by
  exact binary_join_mem_exact s _ a

private theorem packed_right_mem {p : ℕ} [NeZero p] (s : ExactSplit) (j : ℕ)
    (target : Fin p) (cover : List (Fin p)) (b : RightPair) :
    let run := runPackedBuckets s.bucket j target cover
    b∈run.result.right.1 ↔
      b.1∈(rightPartialRecords s.outerPrefix s.rightOuterOutside j).1 ∧
      b.2∈(rightPartialRecords s.innerPrefix s.rightInnerOutside j).1 ∧
      rightRank s.outerPrefix.length b.1+rightRank s.innerPrefix.length b.2=j ∧
        finiteResidue (rightExactKey b)∈(cover.map (· +run.result.shift)).map (target-·) := by
  simpa only [runPackedBuckets, rotatedBucketJoins, List.map_map, Function.comp_def] using
    signed_join_mem_exact s j
      ((cover.map (· +(runPackedBuckets s.bucket j target cover).result.shift)).map (target-·)) b

private theorem packed_rows_complete {p : ℕ} [NeZero p] (s : ExactSplit) (j : ℕ)
    (target : ℤ) (cover : List (Fin p)) (hc : ExactMaskCover s j cover)
    (w : ExactWitness) (hw : ValidExactWitness s w) (hweight : w.weight s=target) :
    let run := runPackedBuckets s.bucket j (finiteResidue target) cover
    ∃ a∈run.result.left.1, ∃ b∈run.result.right.1,
      leftExactKey a+rightExactKey b=target ∧ decodeExactPair s a b=some w := by
  let t : Fin p := finiteResidue target
  let run := runPackedBuckets s.bucket j t cover
  let shift := run.result.shift
  obtain ⟨x,y,hx,hy,hxt,hyt,hrank,hres⟩ := hc w.outerLeft w.innerLeft hw.1 hw.2.1 (-shift)
  let a : LeftPair := ⟨(selectedWeight s.bucket.leftOuter x,x),(selectedWeight s.bucket.leftInner y,y)⟩
  let do' := deltaRow s.outerPrefix x w.outerLeft
  let di' := deltaRow s.innerPrefix y w.innerLeft
  let b : RightPair := ⟨(do'.1+selectedWeight s.rightOuterOutside w.outerRight,
    do'.2.1,do'.2.2,w.outerRight),(di'.1+selectedWeight s.rightInnerOutside w.innerRight,
    di'.2.1,di'.2.2,w.innerRight)⟩
  have ha₀ : a.1∈(binaryRecords s.bucket.leftOuter).1 :=
    (binary_records_correct _ _ _).mpr ⟨hx,rfl⟩
  have ha₁ : a.2∈(binaryRecords s.bucket.leftInner).1 :=
    (binary_records_correct _ _ _).mpr ⟨hy,rfl⟩
  have hr : rightRank s.outerPrefix.length b.1+rightRank s.innerPrefix.length b.2=j := hrank
  have hd₀ : do'∈(signedRecords s.outerPrefix j).1 :=
    delta_row_mem _ _ _ _ (Nat.le.intro (by exact hrank))
  have hd₁ : di'∈(signedRecords s.innerPrefix j).1 :=
    delta_row_mem _ _ _ _ (Nat.le.intro (by rw [Nat.add_comm]; exact hrank))
  have hb₀ : b.1∈(rightPartialRecords s.outerPrefix s.rightOuterOutside j).1 :=
    (right_partial_mem _ _ _ _).mpr ⟨do',hd₀,(selectedWeight s.rightOuterOutside w.outerRight,w.outerRight),
      (binary_records_correct _ _ _).mpr ⟨hw.2.2.1,rfl⟩,rfl⟩
  have hb₁ : b.2∈(rightPartialRecords s.innerPrefix s.rightInnerOutside j).1 :=
    (right_partial_mem _ _ _ _).mpr ⟨di',hd₁,(selectedWeight s.rightInnerOutside w.innerRight,w.innerRight),
      (binary_records_correct _ _ _).mpr ⟨hw.2.2.2,rfl⟩,rfl⟩
  have hx' := apply_delta_row s.outerPrefix x w.outerLeft hxt
  have hy' := apply_delta_row s.innerPrefix y w.innerLeft hyt
  have hdecode : decodeExactPair s a b=some w := by
    rw [(decode_exact_pair_spec s a b).1]
    change (do
      let x' ← applySignedMask s.outerPrefix.length x do'.2.1 do'.2.2
      let y' ← applySignedMask s.innerPrefix.length y di'.2.1 di'.2.2
      pure (⟨x',y',w.outerRight,w.innerRight⟩ : ExactWitness))=some w
    unfold do' di'
    rw [hx',hy']
    rfl
  have hkey : leftExactKey a+rightExactKey b=target :=
    (decode_exact_sound s j a b ⟨ha₀,ha₁⟩ ⟨hb₀,hb₁⟩ w hdecode).2.symm.trans hweight
  have hleftRes : finiteResidue (leftExactKey a)∈cover.map (· +shift) := by
    apply List.mem_map.mpr
    refine ⟨finiteResidue (leftExactKey a)+(-shift),hres,?_⟩
    abel
  have hrightRes : finiteResidue (rightExactKey b)∈(cover.map (· +shift)).map (t-·) := by
    apply List.mem_map.mpr
    refine ⟨finiteResidue (leftExactKey a),hleftRes,?_⟩
    unfold t
    rw [← hkey, finite_residue_add]
    abel
  exact ⟨a,(packed_left_mem s j t cover a).mpr ⟨ha₀,ha₁,hleftRes⟩,
    b,(packed_right_mem s j t cover b).mpr ⟨hb₀,hb₁,hr,hrightRes⟩,hkey,hdecode⟩

/-- From the distinct-sums promise and a valid translate cover, the executable
returns a valid target witness, and returns none exactly when no witness exists. -/
theorem solve_packed_exact_spec {p : ℕ} [NeZero p] (s : ExactSplit) (j : ℕ)
    (target : ℤ) (cover : List (Fin p)) (hd : ExactDistinct s) (hc : ExactMaskCover s j cover) :
    let ans := (solvePackedExact s j target cover).1
    (∀ w, ans=some w → ValidExactWitness s w ∧ w.weight s=target) ∧
    (ans=none ↔ ¬∃ w, ValidExactWitness s w ∧ w.weight s=target) := by
  let t : Fin p := finiteResidue target
  let run := runPackedBuckets s.bucket j t cover
  have hu : ∀ a∈run.result.left.1, ∀ b∈run.result.left.1,
      leftExactKey a=leftExactKey b → a=b := by
    intro a ha b hb he
    exact kept_left_keys_unique (p := p) s hd (cover.map (· +run.result.shift)) a b ha hb he
  have h := exact_join_spec leftExactKey rightExactKey (decodeExactPair s) (decodeExactCharge s)
    target run.result.left.1 run.result.right.1 hu
  constructor
  · intro w hw
    obtain ⟨a,ha,b,hb,hkey,hdec⟩ := h.1 w hw
    obtain ⟨ha₀,ha₁,_⟩ := (packed_left_mem s j t cover a).mp ha
    obtain ⟨hb₀,hb₁,_⟩ := (packed_right_mem s j t cover b).mp hb
    obtain ⟨hv,hweight⟩ := decode_exact_sound s j a b ⟨ha₀,ha₁⟩ ⟨hb₀,hb₁⟩ w hdec
    exact ⟨hv,hweight.trans hkey⟩
  · change ((exactJoin leftExactKey rightExactKey (decodeExactPair s) (decodeExactCharge s)
      target run.result.left.1 run.result.right.1).1=none) ↔ _
    rw [h.2]
    apply not_congr
    constructor
    · rintro ⟨a,ha,b,hb,hkey,hdec⟩
      obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp hdec
      obtain ⟨ha₀,ha₁,_⟩ := (packed_left_mem s j t cover a).mp ha
      obtain ⟨hb₀,hb₁,_⟩ := (packed_right_mem s j t cover b).mp hb
      obtain ⟨hv,hweight⟩ := decode_exact_sound s j a b ⟨ha₀,ha₁⟩ ⟨hb₀,hb₁⟩ w hw
      exact ⟨w,hv,hweight.trans hkey⟩
    · rintro ⟨w,hw,hweight⟩
      obtain ⟨a,ha,b,hb,hkey,hdec⟩ := packed_rows_complete s j target cover hc w hw hweight
      exact ⟨a,ha,b,hb,hkey,by simp [hdec]⟩

/-- The checked executable answer under the original distinct-sums and Hamming-cover
conditions, instantiated on the actual input layout. -/
theorem solve_packed_exact_of_covers {p : ℕ} [NeZero p] (s : ExactSplit) (j : ℕ)
    (target : ℤ) (cover : List (Fin p)) (hd : Distinct s.weights)
    (hc : Covers (Sum.elim
      (fun i : Fin s.outerPrefix.length => s.outerPrefix[i])
      (fun i : Fin s.innerPrefix.length => s.innerPrefix[i]))
      j p (cover.map (ZMod.finEquiv p)).toFinset) :
    let ans := (solvePackedExact s j target cover).1
    (∀ w, ans=some w → ValidExactWitness s w ∧ w.weight s=target) ∧
    (ans=none ↔ ¬∃ w, ValidExactWitness s w ∧ w.weight s=target) :=
  solve_packed_exact_spec s j target cover (exact_distinct_of_distinct s hd)
    (exact_mask_cover_of_prefix s j cover (prefix_mask_cover_of_covers s j cover hc))

private theorem map_sum_le_const {α : Type} (xs : List α) (f : α → ℕ) (bound : ℕ)
    (h : ∀ x∈xs, f x≤bound) : (xs.map f).sum≤xs.length*bound := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have ha := h a (by simp)
    have ht := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    omega

private theorem packed_left_length_bound {p : ℕ} [NeZero p] (s : ExactSplit) (j : ℕ)
    (target : Fin p) (cover : List (Fin p)) :
    (runPackedBuckets s.bucket j target cover).result.left.1.length ≤
      cover.length*2^(s.bucket.leftOuter.length+s.bucket.leftInner.length) := by
  let run := runPackedBuckets s.bucket j target cover
  let allowed := cover.map (· +run.result.shift)
  have h := binary_join_count (binaryRecords s.bucket.leftOuter).1
    (binaryRecords s.bucket.leftInner).1 allowed
  change run.result.left.1.length=_ at h
  rw [h]
  have hc := map_sum_le_const allowed (fun r => (rawLeft s.bucket).count r)
    (rawLeft (p := p) s.bucket).length (fun _ _ => List.count_le_length)
  change (_:ℕ)≤_ at hc
  simpa [allowed,rawLeft,left_pair_volume] using hc

private def exactStageFactor (n records : ℕ) : ℕ := 3*(n+exactDepth records)+n+4

/-- Sorting, array construction, exact probes and the compatibility allowance fit
the kept-row stage. The actual search depth is bounded even if the cover has repetitions. -/
theorem packed_exact_join_stage {p : ℕ} [NeZero p] (n : ℕ) (hn : 17≤n)
    (s : ExactSplit) (target : ℤ) (cover : List (Fin p)) :
    let m := prefixLength n
    let j := layerRadius m
    let ℓ := outsideLeft n m j
    m.choose j≤2*p →
    s.bucket.leftOuter.length+s.bucket.leftInner.length=m+ℓ →
    s.outerPrefix.length+s.innerPrefix.length=m →
    m+ℓ+(s.rightOuterOutside.length+s.rightInnerOutside.length)=n →
    ((solvePackedExact s j target cover).2:ℝ) ≤
      2*cover.length*(exactStageFactor n cover.length:ℝ)*draftStageVolume n 5 := by
  dsimp only
  intro hmod hleft hpref hright
  let j := layerRadius (prefixLength n)
  let run := runPackedBuckets s.bucket j (finiteResidue target) cover
  let L := run.result.left.1.length
  let R := run.result.right.1.length
  let c := cover.length
  let d := n+exactDepth c
  let C := exactStageFactor n c
  have hraw := packed_left_length_bound s j (finiteResidue target) cover
  change L≤c*2^(s.bucket.leftOuter.length+s.bucket.leftInner.length) at hraw
  have hleftLe : s.bucket.leftOuter.length+s.bucket.leftInner.length≤n := by
    rw [hleft]
    omega
  have hprefLe : s.outerPrefix.length+s.innerPrefix.length≤n := by omega
  have hL : L≤c*2^n := hraw.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hleftLe))
  have hd : exactDepth L≤d := by
    apply Nat.clog_le_of_le_pow
    have hc := Nat.le_pow_clog (by decide : 1<2) (c+1)
    have hnz : 1≤(2:ℕ)^n := Nat.one_le_pow _ _ (by decide)
    calc
      L+1 ≤ c*2^n+2^n := Nat.add_le_add hL hnz
      _ = 2^n*(c+1) := by ring
      _ ≤ 2^d := by rw [show d=n+exactDepth c from rfl, pow_add]; exact Nat.mul_le_mul_left _ hc
  have hvisit := exact_join_visits leftExactKey rightExactKey (decodeExactPair s) (decodeExactCharge s)
    target run.result.left.1 run.result.right.1
  change (solvePackedExact s j target cover).2≤
      (3*exactDepth L+2)*L+(exactDepth L+1+decodeExactCharge s)*R at hvisit
  have hfinal : (solvePackedExact s j target cover).2≤C*(L+R) := by
    refine hvisit.trans ?_
    rw [Nat.mul_add]
    apply Nat.add_le_add
    · exact Nat.mul_le_mul_right _ (by dsimp [C,exactStageFactor] at *; omega)
    · exact Nat.mul_le_mul_right _ (by dsimp [C,exactStageFactor,decodeExactCharge] at *; omega)
  have hkept := rotated_bucket_kept_row_budget n hn s.bucket (finiteResidue (p := p) target)
    (packedBucketPrice run.histograms (finiteResidue target)) cover
    (packed_bucket_histograms_exact s.bucket j (finiteResidue target)) hmod hleft hpref hright
  change (L:ℝ)+R≤2*c*draftStageVolume n 5 at hkept
  calc
    _ ≤ (C:ℝ)*((L:ℝ)+R) := by exact_mod_cast hfinal
    _ ≤ (C:ℝ)*(2*c*draftStageVolume n 5) := mul_le_mul_of_nonneg_left hkept (by positivity)
    _ = _ := by unfold C c; ring

/-- The packed runtime envelope with the executable exact stage billed to stage 5. -/
theorem packed_exact_runtime_envelope {p : ℕ} [NeZero p]
    (n primeFactor : ℕ) (hn : 17≤n) (s : ExactSplit) (target : ℤ)
    (cover : List (Fin p)) (baseCost : Fin 6 → ℝ) (baseOverhead allowance : ℝ)
    (hb : 0≤baseOverhead) (ha : 0≤allowance)
    (contract : ∀ i, baseCost i≤baseOverhead*draftStageVolume n i) :
    let m := prefixLength n
    let j := layerRadius m
    let ℓ := outsideLeft n m j
    let K := m.choose j
    let run := runPackedBuckets s.bucket j (finiteResidue target) cover
    let leftHist := run.histograms.1
    let rightHist := run.histograms.2
    let c : ℝ := cover.length
    let dL : ℝ := residueBucketDepth p 0
    let dR : ℝ := residueBucketDepth p j
    let probes := max (dL+2+(dL+4)*c) (dR+2+(dR+4)*c)
    let histogramOverhead := max 6 ((primeFactor:ℝ)*bucketHistogramStageFactor p s.bucket j allowance)
    let exactOverhead := 2*c*(exactStageFactor n cover.length:ℝ)
    K≤2*p → p≤primeFactor*K →
    s.bucket.leftOuter.length+s.bucket.leftInner.length=m+ℓ →
    s.outerPrefix.length+s.innerPrefix.length=m →
    m+ℓ+(s.rightOuterOutside.length+s.rightInnerOutside.length)=n →
    ((binaryRecords s.bucket.leftOuter).1.length:ℝ)≤draftStageVolume n 3 →
    ((binaryRecords s.bucket.leftInner).1.length:ℝ)≤draftStageVolume n 3 →
    ((rightPartialRecords s.outerPrefix s.rightOuterOutside j).1.length:ℝ)≤draftStageVolume n 4 →
    ((rightPartialRecords s.innerPrefix s.rightInnerOutside j).1.length:ℝ)≤draftStageVolume n 4 →
    (∑ i : Fin 6, baseCost i)+(leftHist.rowVisits:ℝ)+rightHist.rowVisits+
      leftHist.digitWork+rightHist.digitWork+allowance*(leftHist.operandBits+rightHist.operandBits)+
      run.result.rotationVisits+run.result.left.2+run.result.right.2+(solvePackedExact s j target cover).2 ≤
      6144*(baseOverhead+exactOverhead+histogramOverhead+((primeFactor:ℝ)+1)*(c+1)+probes+4*c)*
        ((m:ℝ)+1)^2*(2:ℝ)^((432838/1000000:ℝ)*n) := by
  dsimp only
  intro hlow hhigh hleft hprefix houtside hlo hli hro hri
  let j := layerRadius (prefixLength n)
  let visits : ℝ := (solvePackedExact s j target cover).2
  let w : ℝ := 2*cover.length*(exactStageFactor n cover.length:ℝ)
  let extra (i : Fin 6) : ℝ := if i=5 then visits else 0
  let cost (i : Fin 6) := baseCost i+extra i
  have hw : 0≤w := by unfold w; positivity
  have hv : visits≤w*draftStageVolume n 5 :=
    packed_exact_join_stage n hn s target cover hlow hleft hprefix houtside
  have hx (i : Fin 6) : extra i≤w*draftStageVolume n i := by
    by_cases hi : i=5
    · subst i
      exact hv
    · simpa only [extra,if_neg hi] using mul_nonneg hw (draft_stage_volume_nonneg n i)
  have hc (i : Fin 6) : cost i≤(baseOverhead+w)*draftStageVolume n i := by
    rw [add_mul]
    exact add_le_add (contract i) (hx i)
  have h := packed_bucket_runtime_envelope n primeFactor hn s.bucket (finiteResidue target)
    cover cost (baseOverhead+w) allowance (add_nonneg hb hw) ha hc
    hlow hhigh hleft hprefix houtside hlo hli hro hri
  have hs : (∑ i : Fin 6, cost i)=(∑ i : Fin 6, baseCost i)+visits := by
    simp [cost,extra,Finset.sum_add_distrib]
  rw [hs] at h
  convert h using 1
  dsimp [visits,j]
  ring

/-! Executable greedy cover construction. Each centre stores its sphere support
once. In a round its live shifts and support are the two packed convolution inputs. -/

private def hammingDistance : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, z, x => (if z%2=x%2 then 0 else 1)+hammingDistance n (z/2) (x/2)

private theorem hamming_mask_function (n z x : ℕ) :
    hammingDistance n z x=(changes (maskFunction n z) (maskFunction n x)).card := by
  rw [changes_card_indicator]
  induction n generalizing z x with
  | zero => simp [hammingDistance]
  | succ n ih =>
    simp only [hammingDistance,Fin.sum_univ_succ,maskFunction,Fin.cons_zero,Fin.cons_succ,ih]
    by_cases hz : z%2=1 <;> by_cases hx : x%2=1 <;>
      simp [hz,hx,show ¬z%2=1 → z%2=0 by omega,show ¬x%2=1 → x%2=0 by omega]

private theorem hamming_self (n z : ℕ) : hammingDistance n z z=0 := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => simp [hammingDistance,ih]

private theorem hamming_zero_eq (n x z : ℕ) (hx : x<2^n) (hz : z<2^n)
    (h : hammingDistance n z x=0) : x=z := by
  induction n generalizing x z with
  | zero => simp only [pow_zero] at hx hz; omega
  | succ n ih =>
    rw [pow_succ] at hx hz
    by_cases he : z%2=x%2
    · simp only [hammingDistance,if_pos he,Nat.zero_add] at h
      have ht := ih (x/2) (z/2) (by omega) (by omega) h
      omega
    · simp [hammingDistance,he] at h

private def sphereMasks : ℕ → ℕ → ℕ → List ℕ × ℕ
  | _, 0, z => ([z],1)
  | 0, _+1, _ => ([],1)
  | n+1, j+1, z =>
    if j>n then ([],1) else
      let same := sphereMasks n (j+1) (z/2)
      let changed := sphereMasks n j (z/2)
      let keep := mapVisited (fun x => 2*x+z%2) same.1
      let flip := mapVisited (fun x => 2*x+(1-z%2)) changed.1
      let result := appendVisited flip.1 keep.1
      (result.1,1+same.2+changed.2+keep.2+flip.2+result.2)

private theorem hamming_le (n z x : ℕ) : hammingDistance n z x≤n := by
  induction n generalizing z x with
  | zero => simp [hammingDistance]
  | succ n ih =>
    have h := ih (z/2) (x/2)
    simp only [hammingDistance]
    split <;> omega

private theorem sphere_masks_mem (n j z x : ℕ) (hz : z<2^n) :
    x∈(sphereMasks n j z).1 ↔ x<2^n ∧ hammingDistance n z x=j := by
  induction n generalizing j z x with
  | zero =>
    cases j with
    | zero =>
      have he : z=0 := by simpa using hz
      subst z
      simp [sphereMasks,hammingDistance,Nat.lt_one_iff]
    | succ j => simp [sphereMasks,hammingDistance]
  | succ n ih =>
    cases j with
    | zero =>
      simp only [sphereMasks,List.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨hz,hamming_self _ _⟩
      · exact fun h => hamming_zero_eq _ _ _ h.1 hz h.2
    | succ j =>
      by_cases hj : j>n
      · simp only [sphereMasks,if_pos hj,List.not_mem_nil,false_iff]
        exact fun h => (not_le_of_gt (show j+1>n+1 by omega)) (h.2 ▸ hamming_le (n+1) z x)
      · simp only [sphereMasks,if_neg hj,map_visited,append_visited,List.mem_append,List.mem_map]
        rw [pow_succ] at hz ⊢
        have hz' : z/2<2^n := by omega
        constructor
        · rintro (⟨a,ha,rfl⟩|⟨a,ha,rfl⟩)
          · obtain ⟨hab,hh⟩ := (ih _ _ _ hz').mp ha
            exact ⟨by omega,by simp [hammingDistance,show (2*a+z%2)%2=z%2 by omega,
              show (2*a+z%2)/2=a by omega,hh]⟩
          · obtain ⟨hab,hh⟩ := (ih _ _ _ hz').mp ha
            refine ⟨by omega,?_⟩
            simp [hammingDistance,show (2*a+(1-z%2))%2=1-z%2 by omega,
              show (2*a+(1-z%2))/2=a by omega,show z%2≠1-z%2 by omega,hh,Nat.add_comm]
        · rintro ⟨hx,hh⟩
          have hxb : x/2<2^n := by omega
          by_cases hbit : z%2=x%2
          · left
            simp only [hammingDistance,if_pos hbit,Nat.zero_add] at hh
            exact ⟨x/2,(ih _ _ _ hz').mpr ⟨hxb,hh⟩,by omega⟩
          · right
            simp only [hammingDistance,if_neg hbit] at hh
            exact ⟨x/2,(ih _ _ _ hz').mpr ⟨hxb,by omega⟩,by omega⟩

private theorem sphere_masks_length (n j z : ℕ) :
    (sphereMasks n j z).1.length=n.choose j := by
  induction n generalizing j z with
  | zero => cases j <;> simp [sphereMasks]
  | succ n ih =>
    cases j with
    | zero => simp [sphereMasks]
    | succ j =>
      by_cases hj : j>n
      · simp [sphereMasks,hj,Nat.choose_eq_zero_of_lt (show n+1<j+1 by omega)]
      · simp [sphereMasks,hj,map_visited,append_visited,ih,Nat.choose_succ_succ,Nat.add_comm]

private theorem sphere_masks_work (n j z : ℕ) :
    (sphereMasks n j z).2≤(4*n+1)*n.choose j+1 := by
  induction n generalizing j z with
  | zero => cases j <;> simp [sphereMasks]
  | succ n ih =>
    cases j with
    | zero => simp [sphereMasks]
    | succ j =>
      by_cases hj : j>n
      · simp [sphereMasks,hj,Nat.choose_eq_zero_of_lt (show n+1<j+1 by omega)]
      · simp only [sphereMasks,if_neg hj,map_visited,append_visited,List.length_map,
          sphere_masks_length,Nat.choose_succ_succ]
        have h₁ := ih (j+1) (z/2)
        have h₂ := ih j (z/2)
        have hpos := Nat.choose_pos (show j≤n by omega)
        change 1+(sphereMasks n (j+1) (z/2)).2+(sphereMasks n j (z/2)).2+
          n.choose (j+1)+n.choose j+n.choose (j+1)≤
          (4*(n+1)+1)*(n.choose j+n.choose (j+1))+1
        nlinarith [Nat.zero_le (n.choose (j+1))]

private structure CoverRow (p : ℕ) where
  support : List (Fin p)
  supportBins : Array ℕ
  pending : List (Fin p)

private def CoverRow.wellFormed {p : ℕ} (row : CoverRow p) : Prop :=
  row.support.Nodup ∧ row.pending.Nodup ∧
    ∀ r, 0<binValue row.supportBins r.val ↔ r∈row.support

private def initialCoverRow {p : ℕ} (weights : List ℤ) (j z : ℕ) : CoverRow p × ℕ :=
  let sphere := sphereMasks weights.length j z
  let keys := sphere.1.map (fun x => integerResidue p (selectedWeight weights x))
  let bins := incrementBins keys (Array.replicate p 0)
  let support := (List.finRange p).filter (fun r => 0<binValue bins r.val)
  (⟨support,bins,List.finRange p⟩,sphere.2+(weights.length+3)*sphere.1.length+3*p+1)

private theorem initial_cover_row_wf {p : ℕ} (weights : List ℤ) (j z : ℕ) :
    (initialCoverRow (p := p) weights j z).1.wellFormed := by
  refine ⟨(List.nodup_finRange _).filter _,List.nodup_finRange _,?_⟩
  intro r
  simp [initialCoverRow,List.mem_finRange]

private theorem initial_cover_support {p : ℕ} [NeZero p]
    (weights : List ℤ) (j z : ℕ) (r : Fin p) (hz : z<2^weights.length) :
    r∈(initialCoverRow weights j z).1.support ↔
      ∃ x<2^weights.length, hammingDistance weights.length z x=j ∧
        finiteResidue (selectedWeight weights x)=r := by
  simp only [initialCoverRow,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
  rw [bin_value_counts _ _ _ r.isLt, List.count_pos_iff]
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := List.mem_map.mp h
    obtain ⟨hb,hh⟩ := (sphere_masks_mem _ _ _ _ hz).mp hx
    exact ⟨x,hb,hh,Fin.ext he⟩
  · rintro ⟨x,hb,hh,he⟩
    exact List.mem_map.mpr ⟨x,(sphere_masks_mem _ _ _ _ hz).mpr ⟨hb,hh⟩,congrArg Fin.val he⟩

private theorem initial_cover_row_work {p : ℕ} (weights : List ℤ) (j z : ℕ) :
    (initialCoverRow (p := p) weights j z).2 ≤
      (5*weights.length+4)*weights.length.choose j+3*p+2 := by
  have h := sphere_masks_work weights.length j z
  simp only [initialCoverRow,sphere_masks_length]
  nlinarith

private def coverGainHistogram {p : ℕ} (row : CoverRow p) : PackedHistogram :=
  buildRankedHistogram (p := p) 0 (fun _ => 0) (fun _ => 0)
    (fun r => (r.val:ℤ)) (fun r => (r.val:ℤ)) row.pending row.support

private theorem finite_residue_nat_val {p : ℕ} [NeZero p] (r : Fin p) :
    finiteResidue (r.val:ℤ)=r := by
  apply Fin.ext
  change ((r.val:ℤ)%(p:ℤ)).toNat=r.val
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast r.isLt),Int.toNat_natCast]

private theorem cover_gain_counts {p : ℕ} [NeZero p] (row : CoverRow p) (r : Fin p) :
    binValue (coverGainHistogram row).bins r.val =
      (pairResidues (fun y => (y.val:ℤ)) (fun y => (y.val:ℤ)) (fun _ _ => true)
        row.pending row.support).count r := by
  rw [coverGainHistogram,ranked_histogram_exact _ _ _ _ _ _ _
    (fun _ _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _)]
  rfl

private def hitsAt {p : ℕ} [NeZero p] (row : CoverRow p) (r : Fin p) : ℕ :=
  (row.pending.filter (fun y => decide (r-y∈row.support))).length

private theorem cover_gain_hits {p : ℕ} [NeZero p] (row : CoverRow p)
    (h : row.support.Nodup) (r : Fin p) :
    binValue (coverGainHistogram row).bins r.val=hitsAt row r := by
  rw [cover_gain_counts,count_pair_residues]
  simp only [Bool.true_and]
  unfold hitsAt
  induction row.pending with
  | nil => rfl
  | cons y rest ih =>
    simp only [List.map_cons,List.sum_cons]
    have he (b : Fin p) : (integerResidue p ((y.val:ℤ)+b.val) == r.val)=(b == r-y) := by
      have hfin : (finiteResidue ((y.val:ℤ)+b.val):Fin p)=y+b := by
        rw [finite_residue_add,finite_residue_nat_val,finite_residue_nat_val]
      rw [beq_eq_decide,beq_eq_decide]
      congr 1
      apply propext
      change (finiteResidue ((y.val:ℤ)+b.val):Fin p).val=r.val ↔ b=r-y
      rw [hfin, ← Fin.ext_iff]
      exact ⟨fun e => by rw [← e]; abel,fun e => by rw [e]; abel⟩
    simp_rw [he]
    rw [← List.count_eq_length_filter]
    have hc : row.support.count (r-y)=if r-y∈row.support then 1 else 0 := by
      by_cases hm : r-y∈row.support
      · simp [hm,List.count_eq_one_of_mem h hm]
      · simp [hm,List.count_eq_zero_of_not_mem hm]
    rw [hc]
    by_cases hm : r-y∈row.support <;> simp [hm,ih,Nat.add_comm]

private theorem cover_gain_sum {p : ℕ} [NeZero p] (row : CoverRow p) :
    (∑ r : Fin p, binValue (coverGainHistogram row).bins r.val)=row.pending.length*row.support.length := by
  simp only [cover_gain_counts,sum_counts,pairResidues,List.filter_true,List.length_flatMap,List.length_map,
    List.map_const',List.sum_replicate_nat]

private def pendingMass {p : ℕ} (rows : List (CoverRow p)) : ℕ :=
  (rows.map (fun row => row.pending.length)).sum

private def coverGain {p : ℕ} (tables : List PackedHistogram) (r : Fin p) : ℕ :=
  (tables.map (fun table => binValue table.bins r.val)).sum

private def CoverRow.removeHits {p : ℕ} [NeZero p] (row : CoverRow p) (r : Fin p) : CoverRow p :=
  { row with pending := row.pending.filter (fun y => binValue row.supportBins (r-y).val == 0) }

private theorem remove_hits_wf {p : ℕ} [NeZero p] (row : CoverRow p) (r : Fin p)
    (h : row.wellFormed) : (row.removeHits r).wellFormed :=
  ⟨h.1,h.2.1.filter _,h.2.2⟩

private theorem remove_hits_mem {p : ℕ} [NeZero p] (row : CoverRow p) (r y : Fin p)
    (h : row.wellFormed) :
    y∈(row.removeHits r).pending ↔ y∈row.pending ∧ r-y∉row.support := by
  simp only [CoverRow.removeHits,List.mem_filter,beq_iff_eq, ← h.2.2, Nat.not_lt]
  simp

private theorem cover_gain_partition {p : ℕ} [NeZero p] (rows : List (CoverRow p))
    (r : Fin p) (h : ∀ row∈rows, row.wellFormed) :
    coverGain (rows.map coverGainHistogram) r+pendingMass (rows.map (·.removeHits r)) =
      pendingMass rows := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    have hw := h row (by simp)
    have hrest := ih (fun row hr => h row (List.mem_cons_of_mem _ hr))
    have hp := List.length_eq_countP_add_countP (fun y => decide (r-y∈row.support))
      (l := row.pending)
    rw [List.countP_eq_length_filter,List.countP_eq_length_filter] at hp
    have hf :
        (row.pending.filter (fun y => decide ¬decide (r-y∈row.support)=true))=
        (row.removeHits r).pending := by
      simp only [CoverRow.removeHits]
      apply List.filter_congr
      intro y _
      have hf : binValue row.supportBins (r-y).val=0 ↔ r-y∉row.support := by
        rw [← hw.2.2]
        omega
      simp [beq_eq_decide,hf]
    simp only [coverGain,pendingMass,List.map_cons,List.sum_cons,cover_gain_hits row hw.1,hitsAt]
    unfold coverGain pendingMass at hrest
    rw [hf] at hp
    omega

private theorem cover_gain_total {p : ℕ} [NeZero p] (rows : List (CoverRow p)) :
    (∑ r : Fin p, coverGain (rows.map coverGainHistogram) r)=
      (rows.map (fun row => row.pending.length*row.support.length)).sum := by
  induction rows with
  | nil => simp [coverGain]
  | cons row rest ih =>
    change (∑ r : Fin p, (binValue (coverGainHistogram row).bins r.val+
      coverGain (rest.map coverGainHistogram) r))=_
    rw [Finset.sum_add_distrib,cover_gain_sum,ih]
    rfl

private def coverBest {p : ℕ} [NeZero p] (mass : ℕ) (tables : List PackedHistogram) : Fin p :=
  (selectRotation (fun r => mass-coverGain tables r) [0]).1.1

private theorem cover_best_max {p : ℕ} [NeZero p] (rows : List (CoverRow p))
    (h : ∀ row∈rows, row.wellFormed) (r : Fin p) :
    coverGain (rows.map coverGainHistogram) r ≤
      coverGain (rows.map coverGainHistogram) (coverBest (p := p) (pendingMass rows) (rows.map coverGainHistogram)) := by
  let price := fun r : Fin p => pendingMass rows-coverGain (rows.map coverGainHistogram) r
  have hs := select_rotation_spec price [0]
  have he := hs.2.1 r
  rw [hs.1] at he
  have hl : coverGain (rows.map coverGainHistogram) r≤pendingMass rows := by
    have hp := cover_gain_partition rows r h
    omega
  let best := coverBest (p := p) (pendingMass rows) (rows.map coverGainHistogram)
  have hr : coverGain (rows.map coverGainHistogram) best≤pendingMass rows := by
    have hp := cover_gain_partition rows best h
    omega
  change coverGain _ r≤coverGain _ best
  simp only [rotationScore,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
    zero_add] at he
  change pendingMass rows-coverGain _ best≤pendingMass rows-coverGain _ r at he
  omega

private theorem cover_best_decay {p : ℕ} [NeZero p] (rows : List (CoverRow p)) (d : ℕ)
    (hd : d≤p) (h : ∀ row∈rows, row.wellFormed ∧ d≤row.support.length) :
    let best := coverBest (p := p) (pendingMass rows) (rows.map coverGainHistogram)
    pendingMass (rows.map (·.removeHits best))*p≤pendingMass rows*(p-d) := by
  let best := coverBest (p := p) (pendingMass rows) (rows.map coverGainHistogram)
  change pendingMass (rows.map (·.removeHits best))*p≤_
  have hlow : pendingMass rows*d≤(rows.map (fun row => row.pending.length*row.support.length)).sum := by
    induction rows with
    | nil => simp [pendingMass]
    | cons row rest ih =>
      simp only [pendingMass,List.map_cons,List.sum_cons,Nat.add_mul]
      exact add_le_add (Nat.mul_le_mul_left _ (h row (by simp)).2)
        (ih (fun row hr => h row (List.mem_cons_of_mem _ hr)))
  have hhigh : (∑ r : Fin p, coverGain (rows.map coverGainHistogram) r) ≤
      p*coverGain (rows.map coverGainHistogram) best := by
    calc
      _ ≤ ∑ _ : Fin p, coverGain (rows.map coverGainHistogram) best :=
        Finset.sum_le_sum (fun r _ => cover_best_max rows (fun row hr => (h row hr).1) r)
      _ = _ := by simp
  rw [← cover_gain_total] at hlow
  have hg := hlow.trans hhigh
  have hu := cover_gain_partition rows best (fun row hr => (h row hr).1)
  apply Nat.le_of_add_le_add_right (b := pendingMass rows*d)
  calc
    _ ≤ pendingMass (rows.map (·.removeHits best))*p+p*coverGain (rows.map coverGainHistogram) best :=
      Nat.add_le_add_left hg _
    _ = pendingMass rows*p := by
      rw [mul_comm p (coverGain (rows.map coverGainHistogram) best),← Nat.add_mul,add_comm,hu]
    _ = _ := by rw [← Nat.mul_add,Nat.sub_add_cancel hd]

private structure CoverLoopResult (p : ℕ) where
  selected : List (Fin p)
  remaining : ℕ
  visits : ℕ
  operandBits : ℕ

private def coverRoundWork {p : ℕ} (rows : List (CoverRow p))
    (tables : List PackedHistogram) : ℕ :=
  (tables.map (fun table => table.rowVisits+table.digitWork)).sum+
    (p+1)*(2+2*rows.length)+pendingMass rows+8*rows.length

private def coverCheckWork {p : ℕ} (rows : List (CoverRow p)) : ℕ :=
  pendingMass rows+2*rows.length+1

private def greedyCoverLoop {p : ℕ} [NeZero p] : ℕ → List (CoverRow p) → CoverLoopResult p
  | 0, rows => ⟨[],pendingMass rows,coverCheckWork rows,0⟩
  | fuel+1, rows =>
    let mass := pendingMass rows
    if mass=0 then ⟨[],0,coverCheckWork rows,0⟩
    else
      let tables := rows.map coverGainHistogram
      let best := coverBest (p := p) mass tables
      let tail := greedyCoverLoop fuel (rows.map (·.removeHits best))
      ⟨best::tail.selected,tail.remaining,
        coverCheckWork rows+coverRoundWork rows tables+tail.visits,
        (tables.map PackedHistogram.operandBits).sum+tail.operandBits⟩

private theorem greedy_cover_loop_length {p : ℕ} [NeZero p] (fuel : ℕ)
    (rows : List (CoverRow p)) : (greedyCoverLoop fuel rows).selected.length≤fuel := by
  induction fuel generalizing rows with
  | zero => simp [greedyCoverLoop]
  | succ fuel ih =>
    by_cases h : pendingMass rows=0
    · simp [greedyCoverLoop,h]
    · simp [greedyCoverLoop,h,ih]

private theorem greedy_cover_loop_decay {p : ℕ} [NeZero p] (fuel d : ℕ)
    (rows : List (CoverRow p)) (hd : d≤p)
    (h : ∀ row∈rows, row.wellFormed ∧ d≤row.support.length) :
    (greedyCoverLoop fuel rows).remaining*p^fuel≤pendingMass rows*(p-d)^fuel := by
  induction fuel generalizing rows with
  | zero => simp [greedyCoverLoop]
  | succ fuel ih =>
    by_cases hmass : pendingMass rows=0
    · simp [greedyCoverLoop,hmass]
    · let best := coverBest (p := p) (pendingMass rows) (rows.map coverGainHistogram)
      let next := rows.map (·.removeHits best)
      have hn (row) (hm : row∈next) : row.wellFormed ∧ d≤row.support.length := by
        obtain ⟨old,ho,rfl⟩ := List.mem_map.mp hm
        exact ⟨remove_hits_wf old best (h old ho).1,(h old ho).2⟩
      have hs := cover_best_decay rows d hd h
      change pendingMass next*p≤pendingMass rows*(p-d) at hs
      simp only [greedyCoverLoop,if_neg hmass,pow_succ]
      change (greedyCoverLoop fuel next).remaining*(p^fuel*p)≤_
      calc
        _ = ((greedyCoverLoop fuel next).remaining*p^fuel)*p := by ring
        _ ≤ (pendingMass next*(p-d)^fuel)*p := Nat.mul_le_mul_right _ (ih next hn)
        _ = (pendingMass next*p)*(p-d)^fuel := by ring
        _ ≤ (pendingMass rows*(p-d))*(p-d)^fuel := Nat.mul_le_mul_right _ hs
        _ = _ := by ring

private theorem pending_length_le_mass {p : ℕ} (rows : List (CoverRow p))
    (row : CoverRow p) (hr : row∈rows) : row.pending.length≤pendingMass rows := by
  exact List.single_le_sum (l := rows.map (fun row => row.pending.length))
    (fun _ _ => Nat.zero_le _) row.pending.length (List.mem_map.mpr ⟨row,hr,rfl⟩)

private theorem greedy_cover_loop_hits {p : ℕ} [NeZero p] (fuel : ℕ)
    (rows : List (CoverRow p)) (h : ∀ row∈rows, row.wellFormed)
    (hzero : (greedyCoverLoop fuel rows).remaining=0)
    (row : CoverRow p) (hrow : row∈rows) (y : Fin p) (hy : y∈row.pending) :
    ∃ r∈(greedyCoverLoop fuel rows).selected, r-y∈row.support := by
  have hpos : 0<pendingMass rows :=
    (List.length_pos_of_mem hy).trans_le (pending_length_le_mass rows row hrow)
  induction fuel generalizing rows row with
  | zero =>
    exact (hpos.ne' hzero).elim
  | succ fuel ih =>
    let best := coverBest (p := p) (pendingMass rows) (rows.map coverGainHistogram)
    let next := rows.map (·.removeHits best)
    have hn (a) (ha : a∈next) : a.wellFormed := by
      obtain ⟨old,ho,rfl⟩ := List.mem_map.mp ha
      exact remove_hits_wf old best (h old ho)
    simp only [greedyCoverLoop,if_neg hpos.ne'] at hzero ⊢
    change (greedyCoverLoop fuel next).remaining=0 at hzero
    change ∃ r∈best::(greedyCoverLoop fuel next).selected, r-y∈row.support
    by_cases hh : best-y∈row.support
    · exact ⟨best,by simp,hh⟩
    · have hrow' : row.removeHits best∈next := List.mem_map.mpr ⟨row,hrow,rfl⟩
      have hy' := (remove_hits_mem row best y (h row hrow)).mpr ⟨hy,hh⟩
      have hm' := (List.length_pos_of_mem hy').trans_le
        (pending_length_le_mass next (row.removeHits best) hrow')
      obtain ⟨r,hr,hits⟩ := ih next hn hzero (row.removeHits best) hrow' hy' hm'
      exact ⟨r,List.mem_cons_of_mem _ hr,hits⟩

def greedyCoverRounds (m j p : ℕ) : ℕ :=
  (p/(m.choose j/2)+1)*(m+Nat.clog 2 p+1)

private def initialCoverRows (p : ℕ) (weights : List ℤ) (j : ℕ) : List (CoverRow p × ℕ) :=
  (List.range (2^weights.length)).map (initialCoverRow weights j)

structure HammingCoverResult (p : ℕ) where
  residues : List (Fin p)
  remaining : ℕ
  visits : ℕ
  operandBits : ℕ

/-- Build all centre supports and run the maximum-gain greedy loop. The fuel
is the certified geometric-decrease budget used in the paper. -/
def greedyHammingCover {p : ℕ} [NeZero p] (weights : List ℤ) (j : ℕ) : HammingCoverResult p :=
  let setup := initialCoverRows p weights j
  let loop := greedyCoverLoop (greedyCoverRounds weights.length j p) (setup.map Prod.fst)
  ⟨loop.selected,loop.remaining,(setup.map Prod.snd).sum+3*setup.length+loop.visits,loop.operandBits⟩

private theorem initial_cover_rows_length (p : ℕ) (weights : List ℤ) (j : ℕ) :
    (initialCoverRows p weights j).length=2^weights.length := by
  simp [initialCoverRows]

private theorem initial_pending_mass (p : ℕ) (weights : List ℤ) (j : ℕ) :
    pendingMass ((initialCoverRows p weights j).map Prod.fst)=2^weights.length*p := by
  simp [pendingMass,initialCoverRows,List.map_map,Function.comp_def,initialCoverRow,List.map_const']

private theorem initial_cover_is_sphere {p : ℕ} [NeZero p] (weights : List ℤ) (j z : ℕ)
    (hz : z<2^weights.length) :
    ((initialCoverRow (p := p) weights j z).1.support.toFinset.image (ZMod.finEquiv p)) =
    ((sphere (maskFunction weights.length z) j).image
      (fun x => (weight (fun i : Fin weights.length => weights[i]) x : ZMod p))) := by
  classical
  ext s
  constructor
  · intro hs
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨x,_,hham,he⟩ := (initial_cover_support weights j z r hz).mp (List.mem_toFinset.mp hr)
    refine Finset.mem_image.mpr ⟨maskFunction weights.length x,?_,?_⟩
    · exact (mem_sphere _ _ _).mpr ((hamming_mask_function _ _ _).symm.trans hham)
    · rw [weight_mask_function,← finite_residue_zmod,he]
  · intro hs
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hs
    let x := functionMask weights.length f
    have hx := mask_function_encode weights.length f
    have hr := (mem_sphere _ _ _).mp hf
    change maskFunction weights.length x=f at hx
    refine Finset.mem_image.mpr ⟨finiteResidue (selectedWeight weights x),?_,?_⟩
    · apply List.mem_toFinset.mpr
      apply (initial_cover_support weights j z _ hz).mpr
      exact ⟨x,function_mask_bounds _ _,by rwa [hamming_mask_function,hx],rfl⟩
    · rw [finite_residue_zmod,← weight_mask_function,hx]

private theorem certified_initial_support {p : ℕ} [NeZero p]
    (weights : List ℤ) (j z : ℕ) (hz : z<2^weights.length) (hp : p.Prime)
    (hd : Distinct (fun i : Fin weights.length => weights[i]))
    (hs : primeScore (fun i : Fin weights.length => weights[i]) j p≤weights.length.choose j) :
    weights.length.choose j ≤ 2*(initialCoverRow (p := p) weights j z).1.support.length := by
  have h := certified_prime_support (fun i : Fin weights.length => weights[i]) j p hp hd
    (by simpa only [Fintype.card_fin] using hs) (maskFunction weights.length z)
  rw [← initial_cover_is_sphere weights j z hz,
    Finset.card_image_of_injective _ (ZMod.finEquiv p).injective,
    List.toFinset_card_of_nodup (initial_cover_row_wf (p := p) weights j z).1] at h
  simpa only [Fintype.card_fin] using h

private theorem greedy_cover_rounds_small (m j p : ℕ) (hp : 0<p)
    (hK : 2≤m.choose j) (hd : m.choose j/2≤p) :
    (2^m*p)*(p-m.choose j/2)^greedyCoverRounds m j p < p^greedyCoverRounds m j p := by
  let d := m.choose j/2
  have hd0 : 0<d := by dsimp [d]; omega
  have ht : p≤(p/d+1)*d := by
    rw [Nat.add_mul,one_mul,mul_comm (p/d) d]
    have := Nat.mod_lt p hd0
    have := Nat.mod_add_div p d
    omega
  have he : 2^m*p<2^(m+Nat.clog 2 p+1) := by
    rw [pow_succ,pow_add]
    have h := Nat.mul_le_mul_left ((2:ℕ)^m) (Nat.le_pow_clog (by decide : 1<(2:ℕ)) p)
    have hpos : 0<(2:ℕ)^m*2^Nat.clog 2 p := by positivity
    omega
  exact enough_greedy_rounds p d (2^m*p) (p/d+1) (m+Nat.clog 2 p+1)
    hp hd (Nat.succ_pos _) he ht

/-- A certified prime makes the actual greedy run terminate with a Hamming-sphere
cover. The theorem proves coverage by its chosen residues, not existence alone. -/
theorem greedy_hamming_cover_spec {p : ℕ} [NeZero p] (weights : List ℤ) (j : ℕ)
    (hp : p.Prime) (hK : 2≤weights.length.choose j)
    (distinct : Distinct (fun i : Fin weights.length => weights[i]))
    (hscore : primeScore (fun i : Fin weights.length => weights[i]) j p≤weights.length.choose j) :
    let result := greedyHammingCover (p := p) weights j
    result.remaining=0 ∧ result.residues.length≤greedyCoverRounds weights.length j p ∧
      Covers (fun i : Fin weights.length => weights[i]) j p
        (result.residues.map (ZMod.finEquiv p)).toFinset := by
  classical
  let rows := (initialCoverRows p weights j).map Prod.fst
  let fuel := greedyCoverRounds weights.length j p
  let d := weights.length.choose j/2
  let loop := greedyCoverLoop fuel rows
  have hrows (row) (hrow : row∈rows) : row.wellFormed ∧ d≤row.support.length := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hrow
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    have hb := certified_initial_support (p := p) weights j z (List.mem_range.mp hz) hp distinct hscore
    exact ⟨initial_cover_row_wf _ _ _,by dsimp [d]; omega⟩
  have hd : d≤p := by
    have h0 := certified_initial_support (p := p) weights j 0 (by positivity) hp distinct hscore
    have hl : (initialCoverRow (p := p) weights j 0).1.support.length≤p :=
      (List.length_filter_le _ _).trans (by simp)
    dsimp [d]
    omega
  have hdecay := greedy_cover_loop_decay fuel d rows hd hrows
  rw [initial_pending_mass p weights j] at hdecay
  have hzero : loop.remaining=0 := by
    by_contra hn
    have hl : p^fuel≤loop.remaining*p^fuel := by
      simpa using Nat.mul_le_mul_right (p^fuel) (Nat.pos_of_ne_zero hn)
    exact (not_le_of_gt (greedy_cover_rounds_small _ j p hp.pos hK hd)) (hl.trans hdecay)
  refine ⟨hzero,greedy_cover_loop_length fuel rows,?_⟩
  intro z shift
  let mid := functionMask weights.length z
  let y := (ZMod.finEquiv p).symm shift
  let row := (initialCoverRow (p := p) weights j mid).1
  have hm : mid<2^weights.length := function_mask_bounds _ _
  have hr : row∈rows := List.mem_map.mpr
    ⟨initialCoverRow weights j mid,List.mem_map.mpr ⟨mid,List.mem_range.mpr hm,rfl⟩,rfl⟩
  obtain ⟨r,hrsel,hhit⟩ := greedy_cover_loop_hits fuel rows (fun row hr => (hrows row hr).1)
    hzero row hr y (List.mem_finRange y)
  obtain ⟨x,_,hham,hkey⟩ := (initial_cover_support weights j mid (r-y) hm).mp hhit
  refine ⟨maskFunction weights.length x,?_,?_⟩
  · rwa [hamming_mask_function,mask_function_encode] at hham
  · have he : (weight (fun i : Fin weights.length => weights[i]) (maskFunction weights.length x) : ZMod p)
        +shift=ZMod.finEquiv p r := by
      rw [weight_mask_function,← finite_residue_zmod,hkey,map_sub]
      have hy : ZMod.finEquiv p y=shift := (ZMod.finEquiv p).apply_symm_apply _
      rw [hy]
      abel
    rw [he]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,hrsel,rfl⟩)

private theorem residue_list_length_le {p : ℕ} (rows : List (Fin p)) (h : rows.Nodup) :
    rows.length≤p := by
  simpa only [Fintype.card_fin,List.toFinset_card_of_nodup h] using
    (Finset.card_le_univ rows.toFinset)

private theorem pending_mass_le {p : ℕ} (rows : List (CoverRow p))
    (h : ∀ row∈rows, row.wellFormed) : pendingMass rows≤rows.length*p :=
  map_sum_le_const rows (fun row => row.pending.length) p
    (fun row hr => residue_list_length_le row.pending (h row hr).2.1)

private def coverHistogramFactor (p : ℕ) (allowance : ℝ) : ℝ :=
  packedHistogramFactor p 0 (histogramWidth p p) allowance

private theorem cover_gain_histogram_work {p : ℕ} [NeZero p] (row : CoverRow p)
    (h : row.wellFormed) (allowance : ℝ) (ha : 0≤allowance) :
    let table := coverGainHistogram row
    (table.rowVisits:ℝ)+table.digitWork+allowance*table.operandBits≤
      (6+coverHistogramFactor p allowance)*p := by
  have hpending := residue_list_length_le row.pending h.2.1
  have hsupport := residue_list_length_le row.support h.1
  obtain ⟨hr,hd⟩ := ranked_histogram_stage (NeZero.pos p) 0 (fun _ => 0) (fun _ => 0)
    (fun r => (r.val:ℤ)) (fun r => (r.val:ℤ)) row.pending row.support p allowance ha
    (by exact_mod_cast hpending) (by exact_mod_cast hsupport)
  have hw : histogramWidth row.pending.length row.support.length≤histogramWidth p p := by
    have hs : (p+1)*(p+1)<2^histogramWidth p p := by
      simpa [packedMass,packedWidth,histogramWidth] using
        packed_width_safe (List.replicate p 0) (List.replicate p 0)
    have hm : (row.pending.length+1)*(row.support.length+1)≤(p+1)*(p+1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hp : 0<(row.pending.length+1)*(row.support.length+1) := by positivity
    exact Nat.succ_le_of_lt ((Nat.log2_lt hp.ne').mpr (hm.trans_lt hs))
  have hf : packedHistogramFactor p 0 (histogramWidth row.pending.length row.support.length) allowance
      ≤coverHistogramFactor p allowance := by
    have hw' : (histogramWidth row.pending.length row.support.length:ℝ)≤histogramWidth p p :=
      by exact_mod_cast hw
    dsimp [coverHistogramFactor,packedHistogramFactor]
    gcongr
  let table := coverGainHistogram row
  change (table.rowVisits:ℝ)≤6*p at hr
  change (table.digitWork:ℝ)+allowance*table.operandBits≤_ at hd
  have hd' := hd.trans (mul_le_mul_of_nonneg_right hf (by positivity : (0:ℝ)≤p))
  change (table.rowVisits:ℝ)+table.digitWork+allowance*table.operandBits≤_
  linarith

private theorem cover_tables_work {p : ℕ} [NeZero p] (rows : List (CoverRow p))
    (h : ∀ row∈rows, row.wellFormed) (allowance : ℝ) (ha : 0≤allowance) :
    let tables := rows.map coverGainHistogram
    ((tables.map (fun t => (t.rowVisits+t.digitWork:ℕ))).sum:ℝ)+
      allowance*(tables.map PackedHistogram.operandBits).sum≤
      rows.length*((6+coverHistogramFactor p allowance)*p) := by
  induction rows with
  | nil => simp
  | cons row rest ih =>
    have hs := cover_gain_histogram_work row (h row (by simp)) allowance ha
    have ht := ih (fun row hr => h row (List.mem_cons_of_mem _ hr))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    nlinarith

private theorem cover_iteration_work {p : ℕ} [NeZero p] (rows : List (CoverRow p))
    (h : ∀ row∈rows, row.wellFormed) (allowance : ℝ) (ha : 0≤allowance) :
    let tables := rows.map coverGainHistogram
    (coverCheckWork rows:ℝ)+coverRoundWork rows tables+
      allowance*(tables.map PackedHistogram.operandBits).sum≤
      (rows.length+1)*p*(coverHistogramFactor p allowance+24) := by
  let M : ℝ := rows.length
  let F := coverHistogramFactor p allowance
  have hF : 0≤F := histogram_factor_nonneg _ _ _ _ ha
  have hp : (1:ℝ)≤p := by exact_mod_cast NeZero.pos p
  have hMp : M≤M*p := by
    simpa using mul_le_mul_of_nonneg_left hp (show 0≤M by unfold M; positivity)
  have hP : (pendingMass rows:ℝ)≤M*p := by
    change (pendingMass rows:ℝ)≤(rows.length:ℝ)*p
    exact_mod_cast pending_mass_le rows h
  have ht := cover_tables_work rows h allowance ha
  simp only [coverCheckWork,coverRoundWork,Nat.cast_add,Nat.cast_mul,Nat.cast_one,
    Nat.cast_ofNat]
  change _≤(M+1)*p*(F+24)
  change _≤M*((6+F)*p) at ht
  nlinarith [mul_nonneg hF (show (0:ℝ)≤p by positivity)]

private theorem cover_check_bound {p : ℕ} [NeZero p] (rows : List (CoverRow p))
    (h : ∀ row∈rows, row.wellFormed) (allowance : ℝ) (ha : 0≤allowance) :
    (coverCheckWork rows:ℝ)≤(rows.length+1)*p*(coverHistogramFactor p allowance+24) := by
  have hstep := cover_iteration_work rows h allowance ha
  have hnon : 0≤(coverRoundWork rows (rows.map coverGainHistogram):ℝ)+
      allowance*((rows.map coverGainHistogram).map PackedHistogram.operandBits).sum := by positivity
  linarith

private theorem greedy_cover_loop_work {p : ℕ} [NeZero p] (fuel : ℕ)
    (rows : List (CoverRow p)) (h : ∀ row∈rows, row.wellFormed) (allowance : ℝ)
    (ha : 0≤allowance) :
    let result := greedyCoverLoop fuel rows
    (result.visits:ℝ)+allowance*result.operandBits≤
      (fuel+1)*(rows.length+1)*p*(coverHistogramFactor p allowance+24) := by
  have hF : 0≤coverHistogramFactor p allowance := histogram_factor_nonneg _ _ _ _ ha
  induction fuel generalizing rows with
  | zero => simpa [greedyCoverLoop] using cover_check_bound rows h allowance ha
  | succ fuel ih =>
    by_cases hzero : pendingMass rows=0
    · simp only [greedyCoverLoop,if_pos hzero,Nat.cast_zero,mul_zero,add_zero]
      have hcheck := cover_check_bound rows h allowance ha
      have hf : (1:ℝ)≤((fuel+1:ℕ):ℝ)+1 := by push_cast; linarith
      calc
        _ ≤ (rows.length+1)*p*(coverHistogramFactor p allowance+24) := hcheck
        _ = 1*(rows.length+1)*p*(coverHistogramFactor p allowance+24) := by ring
        _ ≤ _ := by gcongr
    · let tables := rows.map coverGainHistogram
      let best := coverBest (p := p) (pendingMass rows) tables
      let next := rows.map (·.removeHits best)
      have hn (row) (hr : row∈next) : row.wellFormed := by
        obtain ⟨old,ho,rfl⟩ := List.mem_map.mp hr
        exact remove_hits_wf old best (h old ho)
      have htail := ih next hn
      have hlen : next.length=rows.length := List.length_map ..
      rw [hlen] at htail
      have hstep := cover_iteration_work rows h allowance ha
      simp only [greedyCoverLoop,if_neg hzero,Nat.cast_add,Nat.cast_one]
      change (coverCheckWork rows:ℝ)+coverRoundWork rows tables+
        (greedyCoverLoop fuel next).visits+allowance*((tables.map PackedHistogram.operandBits).sum+
          ((greedyCoverLoop fuel next).operandBits:ℝ))≤_
      change (coverCheckWork rows:ℝ)+coverRoundWork rows tables+
        allowance*(tables.map PackedHistogram.operandBits).sum≤_ at hstep
      nlinarith

/-- The executable cover's total work before multiplication is specialized.
The allowance is charged per bit of the certified capacity of each product's operands. -/
theorem greedy_hamming_cover_work {p : ℕ} [NeZero p] (weights : List ℤ) (j : ℕ)
    (allowance : ℝ) (ha : 0≤allowance) :
    let m := weights.length
    let K := m.choose j
    let fuel := greedyCoverRounds m j p
    let result := greedyHammingCover (p := p) weights j
    (result.visits:ℝ)+allowance*result.operandBits≤
      (2:ℝ)^m*((5*m+4)*K+3*p+5)+
      (fuel+1)*((2:ℝ)^m+1)*p*(coverHistogramFactor p allowance+24) := by
  let m := weights.length
  let K := m.choose j
  let setup := initialCoverRows p weights j
  let rows := setup.map Prod.fst
  let fuel := greedyCoverRounds m j p
  have hw (row) (hr : row∈rows) : row.wellFormed := by
    obtain ⟨a,hm,rfl⟩ := List.mem_map.mp hr
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hm
    exact initial_cover_row_wf weights j z
  have hs : (setup.map Prod.snd).sum≤2^m*((5*m+4)*K+3*p+2) := by
    rw [← initial_cover_rows_length p weights j]
    apply map_sum_le_const
    intro a ha'
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp ha'
    exact initial_cover_row_work weights j z
  have hlen : setup.length=2^m := initial_cover_rows_length p weights j
  have hrows : rows.length=2^m := by simpa [rows] using hlen
  have hl := greedy_cover_loop_work fuel rows hw allowance ha
  rw [hrows] at hl
  push_cast at hl
  have hs' : ((setup.map Prod.snd).sum:ℝ)≤
      (2:ℝ)^m*((5*(m:ℝ)+4)*(K:ℝ)+3*(p:ℝ)+2) := by exact_mod_cast hs
  change ((setup.map Prod.snd).sum+3*setup.length+(greedyCoverLoop fuel rows).visits:ℕ)+
    allowance*(greedyCoverLoop fuel rows).operandBits≤_
  rw [hlen]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  change _≤(2:ℝ)^m*((5*(m:ℝ)+4)*(K:ℝ)+3*(p:ℝ)+5)+
    ((fuel:ℝ)+1)*((2:ℝ)^m+1)*p*(coverHistogramFactor p allowance+24)
  nlinarith

theorem greedy_cover_rounds_le (m j p factor : ℕ) (hK : 2≤m.choose j)
    (hp : p≤factor*m.choose j) :
    greedyCoverRounds m j p≤(3*factor+1)*(m+Nat.clog 2 p+1) := by
  let d := m.choose j/2
  have hd : m.choose j≤3*d := by dsimp [d]; omega
  have hmul : p≤d*(3*factor) :=
    hp.trans ((Nat.mul_le_mul_left factor hd).trans (by ring_nf; exact le_rfl))
  have hdiv : p/d≤3*factor := Nat.div_le_of_le_mul hmul
  exact Nat.mul_le_mul_right _ (by omega : p/d+1≤3*factor+1)

/-- Cover products use a logarithmic digit width and logarithmic tree depth. -/
theorem greedy_cover_dense_dimensions (p : ℕ) :
    histogramDepth p 0≤Nat.clog 2 p+1 ∧ histogramWidth p p≤2*Nat.clog 2 p+3 := by
  have hp := Nat.le_pow_clog (by decide : 1<(2:ℕ)) p
  constructor
  · apply Nat.clog_le_of_le_pow
    change (0+1)*(2*p)≤_
    rw [Nat.one_mul,pow_succ]
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left 2 hp
  · simpa [two_mul] using histogram_width_le p p (Nat.clog 2 p) (Nat.clog 2 p) hp hp

private def greedyCoverStageFactor (m j p primeFactor : ℕ) (allowance : ℝ) : ℝ :=
  let fuel : ℝ := greedyCoverRounds m j p
  5*m+9+3*primeFactor+2*(fuel+1)*primeFactor*(coverHistogramFactor p allowance+24)

/-- The actual cover construction fits stage 2, with a coefficient depending on
the round count, digit width and multiplication allowance. -/
theorem greedy_hamming_cover_stage {p : ℕ} [NeZero p] (n primeFactor : ℕ)
    (weights : List ℤ) (allowance : ℝ) (ha : 0≤allowance)
    (hwidth : weights.length=prefixLength n)
    (hp : p≤primeFactor*(prefixLength n).choose (layerRadius (prefixLength n))) :
    let m := prefixLength n
    let j := layerRadius m
    let result := greedyHammingCover (p := p) weights j
    (result.visits:ℝ)+allowance*result.operandBits≤
      greedyCoverStageFactor m j p primeFactor allowance*draftStageVolume n 2 := by
  let m := prefixLength n
  let j := layerRadius m
  let K := m.choose j
  let N : ℝ := (2:ℝ)^m
  let F := coverHistogramFactor p allowance+24
  let fuel : ℝ := greedyCoverRounds m j p
  have hw := greedy_hamming_cover_work (p := p) weights j allowance ha
  dsimp only at hw
  rw [hwidth] at hw
  change (greedyHammingCover (p := p) weights j).visits+allowance*
      (greedyHammingCover (p := p) weights j).operandBits≤
    N*((5*(m:ℝ)+4)*(K:ℝ)+3*p+5)+(fuel+1)*(N+1)*p*F at hw
  have hKpos : 0<K := draft_choose_pos n
  have hK : (1:ℝ)≤K := by exact_mod_cast hKpos
  have hN : (1:ℝ)≤N := by
    unfold N
    exact_mod_cast Nat.one_le_pow m 2 (by decide)
  have hp' : (p:ℝ)≤(primeFactor:ℝ)*K := by exact_mod_cast hp
  have hV : N*K=draftStageVolume n 2 := by
    change (2:ℝ)^m*(K:ℝ)=(2:ℝ)^((m:ℝ)+log2 K)
    rw [Real.rpow_add (by norm_num : (0:ℝ)<2),two_rpow_log2 (by exact_mod_cast hKpos),
      Real.rpow_natCast]
  have hF : 0≤F := add_nonneg (histogram_factor_nonneg _ _ _ _ ha) (by norm_num)
  have hinit : (5*(m:ℝ)+4)*(K:ℝ)+3*p+5≤(5*m+9+3*primeFactor)*K := by linarith
  have hloop : (fuel+1)*(N+1)*p*F≤(fuel+1)*(2*N)*((primeFactor:ℝ)*K)*F := by
    gcongr
    linarith
  calc
    _ ≤ _ := hw
    _ ≤ N*((5*(m:ℝ)+9+3*primeFactor)*K)+(fuel+1)*(2*N)*((primeFactor:ℝ)*K)*F :=
      add_le_add (mul_le_mul_of_nonneg_left hinit (by unfold N; positivity)) hloop
    _ = _ := by
      rw [← hV]
      unfold greedyCoverStageFactor
      change _=(5*(m:ℝ)+9+3*primeFactor+2*(fuel+1)*primeFactor*F)*(N*K)
      ring

def ExactSplit.prefixWeights (s : ExactSplit) : List ℤ := s.outerPrefix++s.innerPrefix

private def prefixIndexEquiv (s : ExactSplit) :
    (Fin s.outerPrefix.length ⊕ Fin s.innerPrefix.length) ≃ Fin s.prefixWeights.length :=
  finSumFinEquiv.trans (finCongr (List.length_append ..).symm)

private theorem prefix_index_weight (s : ExactSplit) (i : Fin s.outerPrefix.length ⊕ Fin s.innerPrefix.length) :
    s.prefixWeights[prefixIndexEquiv s i]=Sum.elim
      (fun i => s.outerPrefix[i]) (fun i => s.innerPrefix[i]) i := by
  cases i with
  | inl i =>
    change (s.outerPrefix++s.innerPrefix)[i.val]=s.outerPrefix[i]
    exact List.getElem_append_left i.isLt
  | inr i =>
    change (s.outerPrefix++s.innerPrefix)[s.outerPrefix.length+i.val]=s.innerPrefix[i]
    simp only [List.getElem_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,Fin.getElem_fin]

private theorem cover_reindex_prefix (s : ExactSplit) (j p : ℕ) (cover : Finset (ZMod p))
    (h : Covers (fun i : Fin s.prefixWeights.length => s.prefixWeights[i]) j p cover) :
    Covers (Sum.elim (fun i : Fin s.outerPrefix.length => s.outerPrefix[i])
      (fun i : Fin s.innerPrefix.length => s.innerPrefix[i])) j p cover := by
  let e := prefixIndexEquiv s
  intro z shift
  let center := z ∘ e.symm
  obtain ⟨x,hx,hr⟩ := h center shift
  refine ⟨x ∘ e,?_,?_⟩
  · rw [changes_card_indicator] at hx ⊢
    calc
      _ = ∑ i, if center (e i)=x (e i) then (0:ℕ) else 1 := by simp [center]
      _ = _ := (Equiv.sum_comp e (fun i => if center i=x i then (0:ℕ) else 1)).trans hx
  · have he :
        weight (Sum.elim (fun i : Fin s.outerPrefix.length => s.outerPrefix[i])
          (fun i : Fin s.innerPrefix.length => s.innerPrefix[i])) (x ∘ e) =
        weight (fun i : Fin s.prefixWeights.length => s.prefixWeights[i]) x := by
      simp only [weight,score,Function.comp_apply]
      calc
        _ = ∑ i, s.prefixWeights[e i]*bit (x (e i)) := by
          apply Finset.sum_congr rfl
          intro i _
          exact congrArg (fun w => w*bit (x (e i))) (prefix_index_weight s i).symm
        _ = _ := Equiv.sum_comp e (fun i => s.prefixWeights[i]*bit (x i))
    rwa [he]

private theorem selected_weight_zero (weights : List ℤ) : selectedWeight weights 0=0 := by
  induction weights with
  | nil => rfl
  | cons x xs ih => simp [selectedWeight,ih]

private theorem distinct_prefix_of_distinct (s : ExactSplit) (hd : Distinct s.weights) :
    Distinct (fun i : Fin s.prefixWeights.length => s.prefixWeights[i]) := by
  let e := prefixIndexEquiv s
  let encode (f : Fin s.prefixWeights.length → Bool) : ExactWitness :=
    ⟨functionMask s.outerPrefix.length (fun i => f (e (.inl i))),
      functionMask s.innerPrefix.length (fun i => f (e (.inr i))),0,0⟩
  have valid (f : Fin s.prefixWeights.length → Bool) : ValidExactWitness s (encode f) := by
    have hL : s.outerPrefix.length≤s.bucket.leftOuter.length := by
      simp [ExactSplit.bucket]
    have hR : s.innerPrefix.length≤s.bucket.leftInner.length := by
      simp [ExactSplit.bucket]
    refine ⟨(function_mask_bounds _ _).trans_le (Nat.pow_le_pow_right (by decide) hL),
      (function_mask_bounds _ _).trans_le (Nat.pow_le_pow_right (by decide) hR),
      by positivity,by positivity⟩
  have value (f : Fin s.prefixWeights.length → Bool) :
      (encode f).weight s=weight (fun i : Fin s.prefixWeights.length => s.prefixWeights[i]) f := by
    let x := (encode f).outerLeft
    let y := (encode f).innerLeft
    have hx := mask_concat_weight s.outerPrefix s.leftOuterOutside x 0 (function_mask_bounds _ _)
    have hy := mask_concat_weight s.innerPrefix s.leftInnerOutside y 0 (function_mask_bounds _ _)
    simp only [Nat.mul_zero,selected_weight_zero,add_zero] at hx hy
    change selectedWeight (s.outerPrefix++s.leftOuterOutside) x+
      selectedWeight (s.innerPrefix++s.leftInnerOutside) y+
      selectedWeight s.rightOuterOutside 0+selectedWeight s.rightInnerOutside 0=_
    rw [hx,hy]
    simp only [selected_weight_zero,add_zero]
    rw [← weight_mask_function,← weight_mask_function]
    change weight (fun i : Fin s.outerPrefix.length => s.outerPrefix[i])
      (maskFunction s.outerPrefix.length (functionMask s.outerPrefix.length (fun i => f (e (.inl i)))))+
      weight (fun i : Fin s.innerPrefix.length => s.innerPrefix[i])
      (maskFunction s.innerPrefix.length (functionMask s.innerPrefix.length (fun i => f (e (.inr i)))))=_
    rw [mask_function_encode,mask_function_encode]
    have hsum := Equiv.sum_comp e
      (fun i => s.prefixWeights[i]*bit (f i))
    simp only [Fintype.sum_sum_type,e,prefix_index_weight,Sum.elim_inl,Sum.elim_inr] at hsum
    exact hsum
  intro f g he
  have henc := exact_distinct_of_distinct s hd (encode f) (encode g) (valid f) (valid g)
    ((value f).trans (he.trans (value g).symm))
  funext i
  have hi := e.apply_symm_apply i
  rw [← hi]
  generalize e.symm i=k
  cases k with
  | inl k =>
    have h := congrArg (maskFunction s.outerPrefix.length ∘ ExactWitness.outerLeft) henc
    exact congrFun (by simpa [encode,mask_function_encode] using h :
      (fun k => f (e (Sum.inl k)))=(fun k => g (e (Sum.inl k)))) k
  | inr k =>
    have h := congrArg (maskFunction s.innerPrefix.length ∘ ExactWitness.innerLeft) henc
    exact congrFun (by simpa [encode,mask_function_encode] using h :
      (fun k => f (e (Sum.inr k)))=(fun k => g (e (Sum.inr k)))) k

/-- Run the certified-prime pipeline with an executable greedy cover. -/
def solveGreedyExact {p : ℕ} [NeZero p] (s : ExactSplit) (j : ℕ) (target : ℤ) :
    Option ExactWitness × ℕ :=
  let cover := greedyHammingCover (p := p) s.prefixWeights j
  solvePackedExact s j target cover.residues

theorem solve_greedy_exact_spec {p : ℕ} [NeZero p] (s : ExactSplit) (j : ℕ)
    (target : ℤ) (hp : p.Prime) (hK : 2≤s.prefixWeights.length.choose j)
    (hd : Distinct s.weights)
    (hscore : primeScore (fun i : Fin s.prefixWeights.length => s.prefixWeights[i]) j p≤
      s.prefixWeights.length.choose j) :
    let ans := (solveGreedyExact (p := p) s j target).1
    (∀ w, ans=some w → ValidExactWitness s w ∧ w.weight s=target) ∧
    (ans=none ↔ ¬∃ w, ValidExactWitness s w ∧ w.weight s=target) := by
  let cover := (greedyHammingCover (p := p) s.prefixWeights j).residues
  have hc := (greedy_hamming_cover_spec s.prefixWeights j hp hK (distinct_prefix_of_distinct s hd) hscore).2.2
  exact solve_packed_exact_of_covers s j target cover hd (cover_reindex_prefix s j p _ hc)

/-- The complete counted runtime from a supplied modulus, including construction of
the greedy cover. Prime selection and arithmetic bit-time allowances remain inputs. -/
theorem greedy_exact_runtime_envelope {p : ℕ} [NeZero p]
    (n primeFactor : ℕ) (hn : 17≤n) (s : ExactSplit) (target : ℤ)
    (baseCost : Fin 6 → ℝ) (baseOverhead allowance : ℝ)
    (hb : 0≤baseOverhead) (ha : 0≤allowance)
    (contract : ∀ i, baseCost i≤baseOverhead*draftStageVolume n i) :
    let m := prefixLength n
    let j := layerRadius m
    let ℓ := outsideLeft n m j
    let K := m.choose j
    let constructed := greedyHammingCover (p := p) s.prefixWeights j
    let cover := constructed.residues
    let run := runPackedBuckets s.bucket j (finiteResidue target) cover
    let leftHist := run.histograms.1
    let rightHist := run.histograms.2
    let c : ℝ := cover.length
    let dL : ℝ := residueBucketDepth p 0
    let dR : ℝ := residueBucketDepth p j
    let probes := max (dL+2+(dL+4)*c) (dR+2+(dR+4)*c)
    let histogramOverhead := max 6 ((primeFactor:ℝ)*bucketHistogramStageFactor p s.bucket j allowance)
    let exactOverhead := 2*c*(exactStageFactor n cover.length:ℝ)
    let coverOverhead := greedyCoverStageFactor m j p primeFactor allowance
    K≤2*p → p≤primeFactor*K →
    s.bucket.leftOuter.length+s.bucket.leftInner.length=m+ℓ →
    s.outerPrefix.length+s.innerPrefix.length=m →
    m+ℓ+(s.rightOuterOutside.length+s.rightInnerOutside.length)=n →
    ((binaryRecords s.bucket.leftOuter).1.length:ℝ)≤draftStageVolume n 3 →
    ((binaryRecords s.bucket.leftInner).1.length:ℝ)≤draftStageVolume n 3 →
    ((rightPartialRecords s.outerPrefix s.rightOuterOutside j).1.length:ℝ)≤draftStageVolume n 4 →
    ((rightPartialRecords s.innerPrefix s.rightInnerOutside j).1.length:ℝ)≤draftStageVolume n 4 →
    (∑ i : Fin 6, baseCost i)+(constructed.visits:ℝ)+allowance*constructed.operandBits+
      leftHist.rowVisits+rightHist.rowVisits+leftHist.digitWork+rightHist.digitWork+
      allowance*(leftHist.operandBits+rightHist.operandBits)+
      run.result.rotationVisits+run.result.left.2+run.result.right.2+(solveGreedyExact (p := p) s j target).2 ≤
      6144*(baseOverhead+coverOverhead+exactOverhead+histogramOverhead+
        ((primeFactor:ℝ)+1)*(c+1)+probes+4*c)*((m:ℝ)+1)^2*
        (2:ℝ)^((432838/1000000:ℝ)*n) := by
  dsimp only
  intro hlo hhi hleft hprefix houtside hL₁ hL₂ hR₁ hR₂
  let m := prefixLength n
  let j := layerRadius m
  let constructed := greedyHammingCover (p := p) s.prefixWeights j
  let extra : ℝ := constructed.visits+allowance*constructed.operandBits
  let overhead := greedyCoverStageFactor m j p primeFactor allowance
  let cost (i : Fin 6) := baseCost i+if i=2 then extra else 0
  have hm : s.prefixWeights.length=m := by simpa [ExactSplit.prefixWeights] using hprefix
  have hwork : extra≤overhead*draftStageVolume n 2 :=
    greedy_hamming_cover_stage (p := p) n primeFactor s.prefixWeights allowance ha hm hhi
  have hF : 0≤coverHistogramFactor p allowance := histogram_factor_nonneg _ _ _ _ ha
  have hover : 0≤overhead := by unfold overhead greedyCoverStageFactor; positivity
  have hc (i : Fin 6) : cost i≤(baseOverhead+overhead)*draftStageVolume n i := by
    rw [add_mul]
    apply add_le_add (contract i)
    by_cases hi : i=2
    · subst i
      exact hwork
    · simpa only [if_neg hi] using mul_nonneg hover (draft_stage_volume_nonneg n i)
  have hs : (∑ i : Fin 6, cost i)=(∑ i : Fin 6, baseCost i)+extra := by
    simp [cost,Finset.sum_add_distrib]
  have h := packed_exact_runtime_envelope n primeFactor hn s target constructed.residues
    cost (baseOverhead+overhead) allowance (add_nonneg hb hover) ha hc
      hlo hhi hleft hprefix houtside hL₁ hL₂ hR₁ hR₂
  rw [hs] at h
  convert h using 1
  dsimp [extra,constructed,solveGreedyExact,j,m]
  ring

/-! Batched prime search. All large arithmetic is charged by operand capacity. -/

private def naturalBits (x : ℕ) : ℕ := x.log2+1

private theorem natural_bits_pos (x : ℕ) : 0<naturalBits x := Nat.succ_pos _

private theorem natural_fits_bits (x : ℕ) : x<2^naturalBits x := by
  by_cases hx : x=0
  · subst x
    positivity
  · exact (Nat.log2_lt hx).mp (Nat.lt_succ_self _)

private theorem natural_bits_le {x width : ℕ} (hw : 0<width) (h : x<2^width) :
    naturalBits x≤width := by
  by_cases hx : x=0
  · simpa [naturalBits,hx] using hw
  · exact Nat.succ_le_of_lt ((Nat.log2_lt hx).mpr h)

private def leafVolume {α : Type} (xs : List (α × ℕ)) : ℕ :=
  (xs.map (fun row => naturalBits row.2)).sum

private theorem leaf_volume_append {α : Type} (xs ys : List (α × ℕ)) :
    leafVolume (xs++ys)=leafVolume xs+leafVolume ys := by simp [leafVolume]

private theorem leaf_volume_length {α : Type} (xs : List (α × ℕ)) :
    xs.length≤leafVolume xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    have h := natural_bits_pos a.2
    simp only [leafVolume,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

private inductive ProductTree (α : Type)
  | empty
  | leaf (tag : α) (value bits : ℕ)
  | branch (low high : ProductTree α) (value bits : ℕ)

private def ProductTree.value {α : Type} : ProductTree α → ℕ
  | .empty => 1
  | .leaf _ value _ | .branch _ _ value _ => value

private def ProductTree.bits {α : Type} : ProductTree α → ℕ
  | .empty => 0
  | .leaf _ _ bits | .branch _ _ _ bits => bits

private def ProductTree.leaves {α : Type} : ProductTree α → List (α × ℕ)
  | .empty => []
  | .leaf tag value _ => [(tag,value)]
  | .branch low high .. => low.leaves++high.leaves

private def ProductTree.valid {α : Type} : ProductTree α → Prop
  | .empty => True
  | .leaf _ value bits => bits=naturalBits value
  | .branch low high value bits =>
    low.valid ∧ high.valid ∧ value=low.value*high.value ∧ bits=low.bits+high.bits

private def buildProducts {α : Type} : ℕ → List (α × ℕ) → ProductTree α × ℕ
  | _, [] => (.empty,0)
  | 0, a::_ | _+1, [a] => (.leaf a.1 a.2 (naturalBits a.2),naturalBits a.2)
  | depth+1, a::b::rest =>
    let xs := a::b::rest
    let halves := xs.splitAt ((xs.length+1)/2)
    let low := buildProducts depth halves.1
    let high := buildProducts depth halves.2
    let bits := low.1.bits+high.1.bits
    (.branch low.1 high.1 (low.1.value*high.1.value) bits,low.2+high.2+bits+2*xs.length)

private theorem product_tree_facts {α : Type} (tree : ProductTree α) (h : tree.valid) :
    tree.value=(tree.leaves.map Prod.snd).prod ∧ tree.bits=leafVolume tree.leaves := by
  induction tree with
  | empty => exact ⟨rfl,rfl⟩
  | leaf tag value bits =>
    exact ⟨by simp [ProductTree.value,ProductTree.leaves],
      by simpa [ProductTree.bits,ProductTree.leaves,leafVolume] using h⟩
  | branch low high value bits ihl ihh =>
    obtain ⟨hl,hh,hv,hb⟩ := h
    obtain ⟨hvl,hbl⟩ := ihl hl
    obtain ⟨hvh,hbh⟩ := ihh hh
    change value=((low.leaves++high.leaves).map Prod.snd).prod ∧
      bits=leafVolume (low.leaves++high.leaves)
    simp [hv,hb,hvl,hvh,hbl,hbh,leaf_volume_append]

private theorem product_tree_fits {α : Type} (tree : ProductTree α) (h : tree.valid) :
    tree.value≤2^tree.bits := by
  induction tree with
  | empty => simp [ProductTree.value,ProductTree.bits]
  | leaf tag value bits =>
    change bits=naturalBits value at h
    simpa [ProductTree.value,ProductTree.bits,h] using (natural_fits_bits value).le
  | branch low high value bits ihl ihh =>
    obtain ⟨hl,hh,hv,hb⟩ := h
    change value≤2^bits
    rw [hv,hb,pow_add]
    exact Nat.mul_le_mul (ihl hl) (ihh hh)

private theorem build_products_spec {α : Type} (depth : ℕ) (xs : List (α × ℕ))
    (h : xs.length≤2^depth) :
    let tree := buildProducts depth xs
    tree.1.valid ∧ tree.1.leaves=xs ∧ tree.2≤(3*depth+1)*leafVolume xs := by
  induction depth generalizing xs with
  | zero =>
    rcases xs with _ | ⟨a, _| ⟨b,rest⟩⟩
    · simp [buildProducts,ProductTree.valid,ProductTree.leaves]
    · simp [buildProducts,ProductTree.valid,ProductTree.leaves,leafVolume]
    · simp at h
  | succ depth ih =>
    rcases xs with _ | ⟨a, _|⟨b,rest⟩⟩
    · simp [buildProducts,ProductTree.valid,ProductTree.leaves]
    · simp [buildProducts,ProductTree.valid,ProductTree.leaves,leafVolume]
      exact Nat.le_mul_of_pos_left _ (by omega)
    · let xs := a::b::rest
      let lo := xs.take ((xs.length+1)/2)
      let hi := xs.drop ((xs.length+1)/2)
      have hpow : xs.length≤2^depth*2 := by simpa only [pow_succ] using h
      have hlo : lo.length≤2^depth := by simp only [lo,List.length_take]; omega
      have hhi : hi.length≤2^depth := by simp only [hi,List.length_drop]; omega
      obtain ⟨hlv,hll,hlw⟩ := ih lo hlo
      obtain ⟨hhv,hhl,hhw⟩ := ih hi hhi
      have hvol : leafVolume lo+leafVolume hi=leafVolume xs := by
        rw [← leaf_volume_append,show lo++hi=xs from List.take_append_drop ..]
      have hlb := (product_tree_facts _ hlv).2.trans (congrArg leafVolume hll)
      have hhb := (product_tree_facts _ hhv).2.trans (congrArg leafVolume hhl)
      simp only [buildProducts,List.splitAt_eq]
      change (_ ∧ (buildProducts depth lo).1.leaves++(buildProducts depth hi).1.leaves=xs ∧
        (buildProducts depth lo).2+(buildProducts depth hi).2+
          ((buildProducts depth lo).1.bits+(buildProducts depth hi).1.bits)+2*xs.length≤_)
      refine ⟨⟨hlv,hhv,rfl,rfl⟩,by rw [hll,hhl]; exact List.take_append_drop ..,?_⟩
      rw [hlb,hhb,hvol]
      have hsum := Nat.add_le_add hlw hhw
      rw [← Nat.mul_add,hvol] at hsum
      have hlen := leaf_volume_length xs
      rw [show (3*(depth+1)+1)*leafVolume xs=(3*depth+1)*leafVolume xs+3*leafVolume xs by ring]
      omega

private def remainderPass {α : Type} : ProductTree α → ℕ → List (α × ℕ) × ℕ
  | .empty, _ => ([],0)
  | .leaf tag _ bits, x => ([(tag,x)],bits)
  | .branch low high _ bits, x =>
    let lo := remainderPass low (x%low.value)
    let hi := remainderPass high (x%high.value)
    let joined := appendVisited hi.1 lo.1
    (joined.1,lo.2+hi.2+joined.2+3*bits)

private def batchedRemainders {α : Type} (tree : ProductTree α) (n : ℕ) :
    List (α × ℕ) × ℕ :=
  let pass := remainderPass tree (n%tree.value)
  (pass.1,pass.2+naturalBits n+tree.bits)

private theorem remainder_pass_exact {α : Type} (tree : ProductTree α) (h : tree.valid)
    (n : ℕ) :
    (remainderPass tree (n%tree.value)).1=tree.leaves.map (fun a => (a.1,n%a.2)) := by
  induction tree with
  | empty => rfl
  | leaf => rfl
  | branch lo hi value bits ihl ihh =>
    obtain ⟨hl,hh,hv,_⟩ := h
    have hd₁ : lo.value∣value := ⟨hi.value,hv⟩
    have hd₂ : hi.value∣value := ⟨lo.value,by rw [hv,Nat.mul_comm]⟩
    simp only [remainderPass,append_visited]
    change (remainderPass lo (n%value%lo.value)).1++
      (remainderPass hi (n%value%hi.value)).1=_ at ⊢
    -- appendVisited is accounted for explicitly in the downward pass.
    simp only [ProductTree.leaves,List.map_append,remainder_tree_step n value lo.value hd₁,
      remainder_tree_step n value hi.value hd₂,ihl hl,ihh hh]

private theorem built_remainders_spec {α : Type} (xs : List (α × ℕ)) (n : ℕ) :
    let tree := (buildProducts (exactDepth xs.length) xs).1
    (batchedRemainders tree n).1=xs.map (fun a => (a.1,n%a.2)) := by
  obtain ⟨hv,hl,_⟩ := build_products_spec (exactDepth xs.length) xs (exact_depth_fits _).le
  exact (remainder_pass_exact _ hv n).trans (congrArg (List.map _) hl)

private def ProductTree.height {α : Type} : ProductTree α → ℕ
  | .empty | .leaf .. => 0
  | .branch low high .. => max low.height high.height+1

private theorem build_products_height {α : Type} (depth : ℕ) (xs : List (α × ℕ)) :
    (buildProducts depth xs).1.height≤depth := by
  induction depth generalizing xs with
  | zero => cases xs <;> simp [buildProducts,ProductTree.height]
  | succ depth ih =>
    rcases xs with _ | ⟨a, _|⟨b,rest⟩⟩
    · simp [buildProducts,ProductTree.height]
    · simp [buildProducts,ProductTree.height]
    · simp only [buildProducts,ProductTree.height]
      exact Nat.succ_le_succ (max_le (ih _) (ih _))

private theorem remainder_pass_length {α : Type} (tree : ProductTree α) (n : ℕ) :
    (remainderPass tree n).1.length=tree.leaves.length := by
  induction tree generalizing n with
  | empty => rfl
  | leaf => rfl
  | branch lo hi value bits ihl ihh =>
    simp only [remainderPass,append_visited,List.length_append,ProductTree.leaves,ihl,ihh]

private theorem remainder_pass_work {α : Type} (tree : ProductTree α) (x : ℕ)
    (h : tree.valid) :
    (remainderPass tree x).2≤(4*tree.height+1)*tree.bits := by
  induction tree generalizing x with
  | empty => simp [remainderPass,ProductTree.height,ProductTree.bits]
  | leaf => simp [remainderPass,ProductTree.height,ProductTree.bits]
  | branch lo hi value bits ihl ihh =>
    obtain ⟨hl,hh,_,hb⟩ := h
    let d := max lo.height hi.height
    have ha := (ihl (x%lo.value) hl).trans (Nat.mul_le_mul_right lo.bits
      (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (le_max_left lo.height hi.height)) 1))
    have hc := (ihh (x%hi.value) hh).trans (Nat.mul_le_mul_right hi.bits
      (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (le_max_right lo.height hi.height)) 1))
    change (remainderPass lo (x%lo.value)).2≤(4*d+1)*lo.bits at ha
    change (remainderPass hi (x%hi.value)).2≤(4*d+1)*hi.bits at hc
    have hlb := leaf_volume_length lo.leaves
    rw [← (product_tree_facts _ hl).2] at hlb
    simp only [remainderPass,append_visited,remainder_pass_length,ProductTree.height,ProductTree.bits]
    change _≤(4*(d+1)+1)*bits
    rw [show (4*(d+1)+1)*bits=(4*d+1)*bits+4*bits by ring]
    have hs := Nat.add_le_add ha hc
    rw [← Nat.mul_add,← hb] at hs
    omega

private theorem built_remainders_work {α : Type} (xs : List (α × ℕ)) (n : ℕ) :
    let d := exactDepth xs.length
    let tree := (buildProducts d xs).1
    (batchedRemainders tree n).2≤naturalBits n+(4*d+2)*leafVolume xs := by
  let d := exactDepth xs.length
  let tree := (buildProducts d xs).1
  obtain ⟨hv,hl,_⟩ := build_products_spec d xs (exact_depth_fits _).le
  have hb : tree.bits=leafVolume xs :=
    (product_tree_facts _ hv).2.trans (congrArg leafVolume hl)
  have hw := remainder_pass_work tree (n%tree.value) hv
  have hd : tree.height≤d := build_products_height d xs
  have hm : (4*tree.height+1)*tree.bits≤(4*d+1)*leafVolume xs := by
    rw [hb]
    exact Nat.mul_le_mul_right _ (by omega)
  have hh := hw.trans hm
  change (remainderPass tree (n%tree.value)).2+naturalBits n+tree.bits≤_
  rw [hb,show (4*d+2)*leafVolume xs=(4*d+1)*leafVolume xs+leafVolume xs by ring]
  omega

/-- Mark multiples in dyadic blocks of trial divisors. A block makes at most X
attempts, including writes beyond the array that are discarded. -/
private def sieveBlock (a k : ℕ) : List ℕ :=
  (List.range (2^k)).flatMap fun i =>
    let d := 2^k+i
    if d<2 then [] else (List.range (2^(a-k))).map (fun r => (r+2)*d)

private def sieveMarks (a : ℕ) : List ℕ :=
  (List.range a).flatMap (sieveBlock a)

private theorem list_flatMap_length_le {α β : Type} (xs : List α) (f : α → List β)
    (b : ℕ) (h : ∀ x∈xs, (f x).length≤b) :
    (xs.flatMap f).length≤xs.length*b := by
  rw [List.length_flatMap]
  exact map_sum_le_const xs _ b h

private theorem sieve_marks_length (a : ℕ) : (sieveMarks a).length≤a*2^a := by
  unfold sieveMarks
  have h := list_flatMap_length_le (List.range a) (sieveBlock a) (2^a) (by
    intro k hk
    have hka := List.mem_range.mp hk
    unfold sieveBlock
    have h := list_flatMap_length_le (List.range (2^k))
      (fun i => if 2^k+i<2 then [] else (List.range (2^(a-k))).map (fun r => (r+2)*(2^k+i)))
      (2^(a-k)) (by intro i _; dsimp only; split <;> simp)
    rw [List.length_range,← pow_add,Nat.add_sub_of_le hka.le] at h
    exact h)
  simpa only [List.length_range] using h

private theorem sieve_marks_composites (a q : ℕ) (hq : 2≤q) (hX : q≤2^a) :
    q∈sieveMarks a ↔ ¬q.Prime := by
  constructor
  · intro hm hp
    obtain ⟨k,hk,hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp hm
    by_cases hd : 2^k+i<2
    · simp [hd] at hm
    · simp only [if_neg hd] at hm
      obtain ⟨r,_,he⟩ := List.mem_map.mp hm
      have hdvd : 2^k+i∣q := ⟨r+2,by rw [← he,Nat.mul_comm]⟩
      have hlt : 2^k+i<q := by
        rw [← he]
        nlinarith
      exact (Nat.prime_def_lt'.mp hp).2 _ (by omega) hlt hdvd
  · intro hn
    have hbad : ¬∀ d, 2≤d → d<q → ¬d∣q := by
      intro h
      exact hn (Nat.prime_def_lt'.mpr ⟨hq,h⟩)
    push_neg at hbad
    obtain ⟨d,hd,hdq,b,hb⟩ := hbad
    have hd0 : d≠0 := by omega
    let k := d.log2
    have hda : d<2^a := hdq.trans_le hX
    have hka : k<a := (Nat.log2_lt hd0).mpr hda
    have hlow : 2^k≤d := Nat.log2_self_le hd0
    have hhigh : d<2^(k+1) := natural_fits_bits _
    have hb2 : 2≤b := by
      by_contra! h
      have he : b=0 ∨ b=1 := by omega
      rcases he with rfl|rfl <;> simp at hb <;> omega
    let i := d-2^k
    have hi : i<2^k := by rw [pow_succ] at hhigh; dsimp [i]; omega
    have hei : 2^k+i=d := by dsimp [i]; omega
    have hbound : b≤2^(a-k) := by
      apply Nat.le_of_mul_le_mul_left (c := 2^k) _ (by positivity)
      rw [← pow_add,Nat.add_sub_of_le hka.le]
      exact (Nat.mul_le_mul_right b hlow).trans (hb ▸ hX)
    refine List.mem_flatMap.mpr ⟨k,List.mem_range.mpr hka,?_⟩
    refine List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,?_⟩
    rw [if_neg (by omega : ¬2^k+i<2)]
    refine List.mem_map.mpr ⟨b-2,List.mem_range.mpr (by omega),?_⟩
    rw [hei,Nat.sub_add_cancel hb2,Nat.mul_comm,← hb]

private def sieveWindow (a : ℕ) : List ℕ × ℕ :=
  let X := 2^a
  let low := 2^((a+1)/2)
  let marks := sieveMarks a
  let bins := incrementBins marks (Array.replicate (X+1) 0)
  let primes := (List.range (X+1)).filter fun q => low≤q && binValue bins q==0
  (primes,3*marks.length+(a+3)*(X+1))

private theorem sieve_window_mem (a p : ℕ) (ha : 12≤a) :
    p∈(sieveWindow a).1 ↔ p∈primeWindow a := by
  have hlow : 2≤(2:ℕ)^((a+1)/2) := by
    change (2:ℕ)^1≤_
    exact Nat.pow_le_pow_right (by decide) (by omega)
  simp only [sieveWindow,List.mem_filter,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,
    beq_iff_eq,primeWindow,primesAtMost,Finset.mem_filter,Finset.mem_range]
  by_cases hp : p<2^a+1
  · by_cases hlo : 2^((a+1)/2)≤p
    · rw [bin_value_counts _ _ _ hp]
      have hmark := sieve_marks_composites a p (hlow.trans hlo) (Nat.le_of_lt_succ hp)
      simp [hp,hlo,List.count_eq_zero,hmark]
    · simp [hlo]
  · simp [hp]

private theorem sieve_window_work (a : ℕ) : (sieveWindow a).2≤(4*a+3)*(2^a+1) := by
  have hm := sieve_marks_length a
  simp only [sieveWindow]
  nlinarith

private def ternaryDigit (i : ℕ) : ℤ := if i%3=1 then 1 else if i%3=2 then -1 else 0
private def ternaryDigitCode (x : ℤ) : ℕ := if x=1 then 1 else if x= -1 then 2 else 0

private theorem ternary_digit_values (i : ℕ) :
    ternaryDigit i= -1 ∨ ternaryDigit i=0 ∨ ternaryDigit i=1 := by
  unfold ternaryDigit
  split
  · decide
  · split <;> decide

private theorem ternary_digit_roundtrip (i : ℕ) :
    ternaryDigitCode (ternaryDigit i)=i%3 := by
  by_cases h₁ : i%3=1
  · simp [ternaryDigit,ternaryDigitCode,h₁]
  · by_cases h₂ : i%3=2
    · simp [ternaryDigit,ternaryDigitCode,h₂]
    · simp [ternaryDigit,ternaryDigitCode,show i%3=0 by omega]

private def ternaryFunction : (n : ℕ) → ℕ → Fin n → ℤ
  | 0, _ => Fin.elim0
  | n+1, code => Fin.cons (ternaryDigit code) (ternaryFunction n (code/3))

private def ternaryFunctionCode : (n : ℕ) → (Fin n → ℤ) → ℕ
  | 0, _ => 0
  | n+1, f => 3*ternaryFunctionCode n (fun i => f i.succ)+ternaryDigitCode (f 0)

private theorem ternary_encode_lt (n : ℕ) (f : Fin n → ℤ) :
    ternaryFunctionCode n f<3^n := by
  induction n with
  | zero => simp [ternaryFunctionCode]
  | succ n ih =>
    have h := ih (fun i => f i.succ)
    have hd : ternaryDigitCode (f 0)<3 := by
      unfold ternaryDigitCode
      split
      · decide
      · split <;> decide
    simp only [ternaryFunctionCode,pow_succ]
    omega

private theorem ternary_encode_decode (n code : ℕ) (h : code<3^n) :
    ternaryFunctionCode n (ternaryFunction n code)=code := by
  induction n generalizing code with
  | zero =>
    have h0 : code=0 := by simpa using h
    simp [ternaryFunctionCode,h0]
  | succ n ih =>
    have h' : code/3<3^n := by rw [pow_succ] at h; omega
    simp only [ternaryFunctionCode,ternaryFunction,Fin.cons_succ,Fin.cons_zero,ih _ h',
      ternary_digit_roundtrip]
    omega

private theorem ternary_decode_encode (n : ℕ) (f : Fin n → ℤ)
    (h : ∀ i, f i= -1 ∨ f i=0 ∨ f i=1) : ternaryFunction n (ternaryFunctionCode n f)=f := by
  induction n with
  | zero => funext i; exact i.elim0
  | succ n ih =>
    let tail := ternaryFunctionCode n (fun i => f i.succ)
    let digit := ternaryDigitCode (f 0)
    have hd : digit<3 := by
      unfold digit ternaryDigitCode
      split
      · decide
      · split <;> decide
    have hb : ternaryDigit (3*tail+digit)=f 0 := by
      unfold ternaryDigit
      rw [show (3*tail+digit)%3=digit by omega]
      rcases h 0 with h0|h0|h0 <;> simp [digit,ternaryDigitCode,h0]
    simp only [ternaryFunctionCode,ternaryFunction]
    change Fin.cons (ternaryDigit (3*tail+digit)) (ternaryFunction n ((3*tail+digit)/3))=f
    rw [hb,show (3*tail+digit)/3=tail by omega,ih _ (fun i => h i.succ)]
    exact Fin.cons_self_tail f

private theorem ternary_function_values (n code : ℕ) (i : Fin n) :
    ternaryFunction n code i= -1 ∨ ternaryFunction n code i=0 ∨ ternaryFunction n code i=1 := by
  induction n generalizing code with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa only [ternaryFunction,Fin.cons_zero] using ternary_digit_values code
    · simpa only [ternaryFunction,Fin.cons_succ] using ih (code/3) i

private def measureDirection : List ℤ → ℕ → ℤ × ℕ
  | [], _ => (0,0)
  | w::ws, code =>
    let digit := ternaryDigit code
    let tail := measureDirection ws (code/3)
    (w*digit+tail.1,(if digit=0 then 0 else 1)+tail.2)

private def listWeights (weights : List ℤ) (i : Fin weights.length) : ℤ := weights[i]

private theorem measured_direction_exact (weights : List ℤ) (code : ℕ) :
    (measureDirection weights code).1=score (listWeights weights) (ternaryFunction weights.length code) ∧
    (measureDirection weights code).2=(support (ternaryFunction weights.length code)).card := by
  induction weights generalizing code with
  | nil => simp [measureDirection,score,support]
  | cons w ws ih =>
    have hsize (f : Fin (ws.length+1) → ℤ) :
        (support f).card=∑ i, if f i=0 then (0:ℕ) else 1 := by
      classical
      rw [support,Finset.card_eq_sum_ones,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : f i=0 <;> simp [h]
    obtain ⟨hv,hr⟩ := ih (code/3)
    have ht : (measureDirection ws (code/3)).2=
        ∑ i, if ternaryFunction ws.length (code/3) i=0 then (0:ℕ) else 1 := by
      rw [hr,support,Finset.card_eq_sum_ones,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : ternaryFunction ws.length (code/3) i=0 <;> simp [h]
    constructor
    · simp only [measureDirection,score,Fin.sum_univ_succ,ternaryFunction,List.length_cons,
        Fin.cons_zero,Fin.cons_succ]
      exact congrArg (fun s => w*ternaryDigit code+s) hv
    · simp only [measureDirection,List.length_cons,hsize,Fin.sum_univ_succ,ternaryFunction,
        Fin.cons_zero,Fin.cons_succ,ht]

private def prefixAbsMass (weights : List ℤ) : ℕ := (weights.map Int.natAbs).sum
def primeMagnitudeBits (weights : List ℤ) : ℕ := naturalBits (prefixAbsMass weights)

private theorem list_score_abs_le (weights : List ℤ) (f : Fin weights.length → ℤ)
    (h : ∀ i, f i= -1 ∨ f i=0 ∨ f i=1) :
    (score (listWeights weights) f).natAbs≤prefixAbsMass weights := by
  induction weights with
  | nil => simp [score,prefixAbsMass]
  | cons w ws ih =>
    have ht := ih (fun i => f i.succ) (fun i => h i.succ)
    simp only [score,List.length_cons,Fin.sum_univ_succ]
    change (w*f 0+score (listWeights ws) (fun i => f i.succ)).natAbs≤
      w.natAbs+prefixAbsMass ws
    have hw : (w*f 0).natAbs≤w.natAbs := by
      rcases h 0 with h0|h0|h0 <;> simp [h0]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add hw ht)

private theorem ternary_is_delta {n : ℕ} (f : Fin n → ℤ)
    (h : ∀ i, f i= -1 ∨ f i=0 ∨ f i=1) :
    ∃ x y : Fin n → Bool, f=delta x y := by
  refine ⟨fun i => decide (f i=1),fun i => decide (f i= -1),funext fun i => ?_⟩
  rcases h i with hi|hi|hi <;> simp [delta,hi,bit]

private theorem ternary_score_nonzero (weights : List ℤ) (d : Fin weights.length → ℤ)
    (hd : Distinct (listWeights weights)) (hne : d≠0)
    (h : ∀ i, d i= -1 ∨ d i=0 ∨ d i=1) :
    (score (listWeights weights) d).natAbs≠0 := by
  obtain ⟨x,y,rfl⟩ := ternary_is_delta d h
  intro hz
  have hz' := Int.natAbs_eq_zero.mp hz
  have he := weight_add_score_delta (listWeights weights) x y
  rw [hz',add_zero] at he
  obtain rfl := hd he
  exact hne (funext fun i => by simp [delta])

private def levelCodes (weights : List ℤ) (r : ℕ) : List ℕ :=
  (List.range (3^weights.length)).filter fun code => (measureDirection weights code).2==2*r

private def levelFactors (weights : List ℤ) (r : ℕ) : List (ℕ × ℕ) :=
  (levelCodes weights r).map fun code => (code,(measureDirection weights code).1.natAbs)

private theorem level_length_le (weights : List ℤ) (r : ℕ) :
    (levelFactors weights r).length≤3^weights.length := by
  unfold levelFactors levelCodes
  simpa [List.length_range] using
    List.length_filter_le (fun code => (measureDirection weights code).2==2*r) (List.range (3^weights.length))

private theorem level_factor_volume (weights : List ℤ) (r : ℕ) :
    leafVolume (levelFactors weights r)≤3^weights.length*primeMagnitudeBits weights := by
  unfold leafVolume
  refine (map_sum_le_const _ _ _ ?_).trans (Nat.mul_le_mul_right _ (level_length_le weights r))
  intro row hrow
  obtain ⟨code,_,rfl⟩ := List.mem_map.mp hrow
  apply natural_bits_le (natural_bits_pos _)
  rw [(measured_direction_exact weights code).1]
  exact (list_score_abs_le weights _ (ternary_function_values _ _)).trans_lt (natural_fits_bits _)

private def squarePower (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (1,0)
  | fuel+1, e =>
    if e=0 then (1,0) else
      let half := squarePower p fuel (e/2)
      let square := half.1*half.1
      if e%2=0 then (square,half.2+1) else (square*p,half.2+2)

private theorem square_power_exact (p fuel e : ℕ) (h : e<2^fuel) :
    (squarePower p fuel e).1=p^e := by
  induction fuel generalizing e with
  | zero =>
    have he : e=0 := by simpa using h
    simp [squarePower,he]
  | succ fuel ih =>
    by_cases he : e=0
    · simp [squarePower,he]
    · have h₁ : e/2<2^fuel := by rw [pow_succ] at h; omega
      simp only [squarePower,if_neg he,ih _ h₁]
      by_cases hb : e%2=0
      · rw [if_pos hb,← pow_add,show e/2+e/2=e by omega]
      · rw [if_neg hb,← pow_add,← pow_succ,show e/2+e/2+1=e by omega]

private theorem square_power_steps (p fuel e : ℕ) : (squarePower p fuel e).2≤2*fuel := by
  induction fuel generalizing e with
  | zero => simp [squarePower]
  | succ fuel ih =>
    have h := ih (e/2)
    simp only [squarePower]
    split
    · simp
    · split <;> omega

private def primePower (p e : ℕ) : ℕ := (squarePower p (exactDepth e) e).1

private theorem prime_power_exact (p e : ℕ) : primePower p e=p^e :=
  square_power_exact p _ _ (exact_depth_fits _)

private def greatestPassing (ok : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, low, _ => (low,0)
  | fuel+1, low, high =>
    if low<high then
      let i := (low+high+1)/2
      let tail := if ok i then greatestPassing ok fuel i high
        else greatestPassing ok fuel low (i-1)
      (tail.1,tail.2+1)
    else (low,0)

private theorem greatest_passing_exact (ok : ℕ → Bool) (fuel low high answer : ℕ)
    (ha : low≤answer) (hb : answer≤high) (hc : high-low<2^fuel)
    (h : ∀ i, ok i ↔ i≤answer) : (greatestPassing ok fuel low high).1=answer := by
  induction fuel generalizing low high with
  | zero =>
    simp only [pow_zero] at hc
    simp [greatestPassing,show low=answer by omega]
  | succ fuel ih =>
    by_cases he : low<high
    · let i := (low+high+1)/2
      rw [pow_succ] at hc
      have hleft : i-1-low<2^fuel := by dsimp [i]; omega
      have hright : high-i<2^fuel := by dsimp [i]; omega
      simp only [greatestPassing,if_pos he]
      by_cases hok : ok i
      · exact show (if ok i then greatestPassing ok fuel i high else greatestPassing ok fuel low (i-1)).1=
          answer by rw [if_pos hok]; exact ih _ _ ((h i).mp hok) hb hright
      · exact show (if ok i then greatestPassing ok fuel i high else greatestPassing ok fuel low (i-1)).1=
          answer by
          rw [if_neg hok]
          have hh : ¬i≤answer := fun hi => hok ((h i).mpr hi)
          exact ih _ _ ha (by omega) hleft
    · simp only [greatestPassing,if_neg he]
      omega

private theorem greatest_passing_steps (ok : ℕ → Bool) (fuel low high : ℕ) :
    (greatestPassing ok fuel low high).2≤fuel := by
  induction fuel generalizing low high with
  | zero => simp [greatestPassing]
  | succ fuel ih =>
    simp only [greatestPassing]
    split
    · split <;> exact Nat.succ_le_succ (ih _ _)
    · omega

private def clippedContribution (cap charge p rem : ℕ) : ℕ :=
  if rem=0 then cap+1 else
    let bound := cap/charge
    let v := greatestPassing (fun e => rem%primePower p e==0) (exactDepth bound) 0 bound
    min (cap+1) (charge*v.1)

private theorem clipped_contribution_exact (cap charge p x : ℕ)
    (hp : p.Prime) (hx : x≠0) (hw : 0<charge) :
    clippedContribution cap charge p (x%primePower p (cap/charge+1))=
      min (cap+1) (charge*x.factorization p) := by
  rw [prime_power_exact]
  let rem := x%p^(cap/charge+1)
  by_cases hr : rem=0
  · have hg := zero_remainder_exceeds_cap hp hx cap charge hw hr
    change clippedContribution cap charge p rem=_
    simp [clippedContribution,hr,min_eq_left (Nat.succ_le_of_lt hg)]
  · have hval : rem.factorization p=x.factorization p :=
      nonzero_remainder_valuation hp hx hr
    have hb : x.factorization p≤cap/charge := by
      by_contra hh
      have he : cap/charge+1≤x.factorization p := by omega
      exact hr (Nat.mod_eq_zero_of_dvd ((hp.pow_dvd_iff_le_factorization hx).mpr he))
    change clippedContribution cap charge p rem=_
    simp only [clippedContribution,if_neg hr]
    rw [greatest_passing_exact _ _ _ _ (x.factorization p) (Nat.zero_le _) hb
      (by simpa only [Nat.sub_zero] using exact_depth_fits (cap/charge))]
    intro e
    rw [beq_iff_eq,prime_power_exact,← Nat.dvd_iff_mod_eq_zero,
      hp.pow_dvd_iff_le_factorization hr,hval]

private theorem nat_product_nonzero {α : Type} (xs : List α) (f : α → ℕ)
    (h : ∀ x∈xs, f x≠0) : (xs.map f).prod≠0 := by
  induction xs with
  | nil => simp
  | cons a rest ih => simp [h a (by simp),ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem level_factor_nonzero (weights : List ℤ) (r : ℕ) (hr : 0<r)
    (hd : Distinct (listWeights weights)) (a : ℕ × ℕ) (ha : a∈levelFactors weights r) :
    a.2≠0 := by
  obtain ⟨code,hc,rfl⟩ := List.mem_map.mp ha
  have hk := (List.mem_filter.mp hc).2
  rw [beq_iff_eq,(measured_direction_exact weights code).2] at hk
  have hn : ternaryFunction weights.length code≠0 := by
    intro he
    rw [he] at hk
    simp [support] at hk
    omega
  change (measureDirection weights code).1.natAbs≠0
  rw [(measured_direction_exact weights code).1]
  exact ternary_score_nonzero weights _ hd hn (ternary_function_values _ _)

private def levelCharge (m j r : ℕ) : ℕ := (m-2*r).choose (j-r)

private def levelProducts (weights : List ℤ) (r : ℕ) : ProductTree ℕ × ℕ :=
  let factors := levelFactors weights r
  buildProducts (exactDepth factors.length) factors

private theorem level_products_spec (weights : List ℤ) (r : ℕ) :
    let tree := levelProducts weights r
    tree.1.valid ∧ tree.1.leaves=levelFactors weights r ∧
      tree.2≤(3*exactDepth (levelFactors weights r).length+1)*leafVolume (levelFactors weights r) :=
  build_products_spec _ _ (exact_depth_fits _).le

private theorem level_product_value (weights : List ℤ) (r : ℕ) :
    (levelProducts weights r).1.value=((levelFactors weights r).map Prod.snd).prod := by
  obtain ⟨hv,hl,_⟩ := level_products_spec weights r
  rw [(product_tree_facts _ hv).1,hl]

private theorem level_product_nonzero (weights : List ℤ) (r : ℕ) (hr : 0<r)
    (hd : Distinct (listWeights weights)) : (levelProducts weights r).1.value≠0 := by
  rw [level_product_value]
  exact nat_product_nonzero _ _ (level_factor_nonzero weights r hr hd)

private def levelDirectionSet (m j r : ℕ) : Finset (Fin m → ℤ) := by
  classical
  exact (ternaryLayerDirections j).filter (fun d => (support d).card=2*r)

private theorem level_codes_image (weights : List ℤ) (j r : ℕ) (hr : 0<r) (hj : r≤j) :
    (by classical exact (levelCodes weights r).toFinset.image (ternaryFunction weights.length)) =
      levelDirectionSet weights.length j r := by
  classical
  ext d
  simp only [levelDirectionSet,Finset.mem_image,Finset.mem_filter,List.mem_toFinset,levelCodes,List.mem_filter,
    List.mem_range,beq_iff_eq]
  constructor
  · rintro ⟨code,⟨_,hs⟩,rfl⟩
    rw [(measured_direction_exact weights code).2] at hs
    refine ⟨?_,hs⟩
    obtain ⟨x,y,he⟩ := ternary_is_delta _ (ternary_function_values weights.length code)
    refine Finset.mem_filter.mpr ⟨?_,?_,?_,?_⟩
    · exact Finset.mem_image.mpr ⟨(x,y),by simp,he.symm⟩
    · intro h
      rw [h] at hs
      have hz : (support (0 : Fin weights.length → ℤ)).card=0 := by simp [support]
      omega
    · exact ⟨r,by omega⟩
    · omega
  · rintro ⟨hd,hs⟩
    let code := ternaryFunctionCode weights.length d
    have he : ternaryFunction weights.length code=d :=
      ternary_decode_encode _ _ (ternary_direction_facts hd).1
    exact ⟨code,⟨ternary_encode_lt _ _,(measured_direction_exact weights code).2.trans
      (by rwa [he])⟩,he⟩

private theorem level_product_valuation (weights : List ℤ) (j r p : ℕ)
    (hr : 0<r) (hj : r≤j) (hd : Distinct (listWeights weights)) :
    (levelProducts weights r).1.value.factorization p =
      ∑ d ∈ levelDirectionSet weights.length j r, (score (listWeights weights) d).natAbs.factorization p := by
  classical
  let codes := levelCodes weights r
  let val := fun code => (measureDirection weights code).1.natAbs
  have hn : codes.Nodup := List.nodup_range.filter _
  have hi : Set.InjOn (ternaryFunction weights.length) (↑codes.toFinset : Set ℕ) := by
    intro a ha b hb he
    have ha' := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp ha)).1
    have hb' := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hb)).1
    simpa only [ternary_encode_decode _ _ ha',ternary_encode_decode _ _ hb'] using
      congrArg (ternaryFunctionCode weights.length) he
  have hnonzero (code) (hc : code∈codes.toFinset) : val code≠0 :=
    level_factor_nonzero weights r hr hd (code,val code)
      (List.mem_map.mpr ⟨code,List.mem_toFinset.mp hc,rfl⟩)
  rw [level_product_value]
  simp only [levelFactors,List.map_map,Function.comp_def]
  change (codes.map val).prod.factorization p=_
  rw [← List.prod_toFinset val hn,Nat.factorization_prod_apply hnonzero,
    ← level_codes_image weights j r hr hj,Finset.sum_image hi]
  apply Finset.sum_congr rfl
  intro code _
  rw [show val code=(score (listWeights weights) (ternaryFunction weights.length code)).natAbs from
    congrArg Int.natAbs (measured_direction_exact weights code).1]

private def scoreLevels (j : ℕ) : List ℕ := (List.range j).map (·+1)

private theorem score_levels_mem (j r : ℕ) : r∈scoreLevels j ↔ 0<r ∧ r≤j := by
  simp only [scoreLevels,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨a,ha,rfl⟩
    omega
  · intro h
    exact ⟨r-1,by omega,by omega⟩

private theorem score_levels_nodup (j : ℕ) : (scoreLevels j).Nodup :=
  List.nodup_range.map (fun _ _ h => by omega)

private theorem level_charge_pos (m j r : ℕ) (h : 2*j≤m) (hr : r≤j) :
    0<levelCharge m j r := Nat.choose_pos (by omega)

private theorem prime_score_by_levels (weights : List ℤ) (j p : ℕ)
    (hd : Distinct (listWeights weights)) :
    primeScore (listWeights weights) j p =
      ((scoreLevels j).map (fun r => levelCharge weights.length j r*
        (levelProducts weights r).1.value.factorization p)).sum := by
  classical
  let dirs := ternaryLayerDirections (ι := Fin weights.length) j
  let half (d : Fin weights.length → ℤ) := (support d).card/2
  have hsize (d) (hd' : d∈dirs) : (support d).card=2*half d := by
    obtain ⟨k,hk⟩ := (ternary_direction_facts hd').2.1
    dsimp [half]
    omega
  have hmaps (d) (hh : d∈dirs) : half d∈(scoreLevels j).toFinset := by
    apply List.mem_toFinset.mpr
    rw [score_levels_mem]
    have hne : d≠0 := (Finset.mem_filter.mp hh).2.1
    have hcard : 0<(support d).card := by
      by_contra! hn
      have he : (support d).card=0 := by omega
      apply hne
      funext i
      have hmem : i∉support d := by rw [Finset.card_eq_zero.mp he]; simp
      exact not_not.mp (fun hi => hmem ((mem_support d i).mpr hi))
    have hbd := (ternary_direction_facts hh).2.2
    have hs := hsize d hh
    omega
  change ∑ d ∈ dirs, _=_
  rw [← List.sum_toFinset _ (score_levels_nodup j),← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro r hr
  obtain ⟨hr0,hrj⟩ := (score_levels_mem _ _).mp (List.mem_toFinset.mp hr)
  rw [level_product_valuation weights j r p hr0 hrj hd,Finset.mul_sum]
  have hs : dirs.filter (fun d => half d=r)=dirs.filter (fun d => (support d).card=2*r) := by
    ext d
    simp only [Finset.mem_filter]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨h₁,by have := hsize d h₁; omega⟩
  rw [hs]
  change _=∑ d ∈ dirs.filter (fun d => (support d).card=2*r),
    levelCharge weights.length j r*(score (listWeights weights) d).natAbs.factorization p
  apply Finset.sum_congr rfl
  intro d h
  have he := (Finset.mem_filter.mp h).2
  simp [directionCharge,Fintype.card_fin,levelCharge,he,show 2*r/2=r by omega]

private def chooseByDivision (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => chooseByDivision n k*(n-k)/(k+1)

private theorem choose_by_division_eq (n k : ℕ) : chooseByDivision n k=n.choose k := by
  induction k with
  | zero => simp [chooseByDivision]
  | succ k ih =>
    rw [chooseByDivision,ih,← Nat.choose_succ_right_eq]
    exact Nat.mul_div_cancel _ (Nat.succ_pos _)

private def writePriceBins : List (ℕ × ℕ) → Array ℕ → Array ℕ
  | [], bins => bins
  | (key,price)::rest, bins => writePriceBins rest (bins.setIfInBounds key price)

private theorem write_price_bins_exact (keys : List ℕ) (price : ℕ → ℕ)
    (bins : Array ℕ) (q : ℕ) (h : q<bins.size) :
    binValue (writePriceBins (keys.map (fun p => (p,price p))) bins) q =
      if q∈keys then price q else binValue bins q := by
  induction keys generalizing bins with
  | nil => simp [writePriceBins]
  | cons p rest ih =>
    simp only [List.map_cons,writePriceBins]
    rw [ih _ (by simpa using h)]
    by_cases hr : q∈rest
    · simp [hr]
    · by_cases he : q=p
      · subst p
        simp [binValue,hr,h]
      · simp [binValue,hr,he,Ne.symm he]

private structure PrimeLevelResult where
  prices : Array ℕ
  directionWork : ℕ
  windowWork : ℕ

private def valuationWorkFactor (a cap : ℕ) : ℕ :=
  let d := exactDepth (cap+1)
  (2*d+4)*(d+2)*((a+1)*(cap+1)+1)

private theorem valuation_work_charge (a cap charge p residue : ℕ) :
    let d := exactDepth (cap+1)
    let bound := cap/charge
    let powerSteps := (squarePower p (exactDepth (bound+1)) (bound+1)).2
    let queries := (greatestPassing (fun e => residue%primePower p e==0)
      (exactDepth bound) 0 bound).2
    (powerSteps+(2*d+2)*queries+4)*((a+1)*(cap+1)+1)≤valuationWorkFactor a cap := by
  let bound := cap/charge
  let d := exactDepth (cap+1)
  have hb : bound≤cap := Nat.div_le_self _ _
  have hdepth : exactDepth (bound+1)≤d := Nat.clog_mono_right _ (by omega)
  have hdepth' : exactDepth bound≤d := Nat.clog_mono_right _ (by omega)
  have hp := (square_power_steps p (exactDepth (bound+1)) (bound+1)).trans
    (Nat.mul_le_mul_left _ hdepth)
  have hq := (greatest_passing_steps (fun e => residue%primePower p e==0)
    (exactDepth bound) 0 bound).trans hdepth'
  have hm := Nat.mul_le_mul_left (2*d+2) hq
  unfold valuationWorkFactor
  apply Nat.mul_le_mul_right
  dsimp only
  change _≤(2*d+4)*(d+2)
  nlinarith

private def primeLevel (weights : List ℤ) (j r a cap : ℕ) (primes : List ℕ) : PrimeLevelResult :=
  let charge := chooseByDivision (weights.length-2*r) (j-r)
  let exponent := cap/charge+1
  let factors := levelProducts weights r
  let moduli := primes.map fun p => (p,primePower p exponent)
  let products := buildProducts (exactDepth primes.length) moduli
  let remainders := batchedRemainders products.1 factors.1.value
  let rows := remainders.1.map fun (p,residue) => (p,clippedContribution cap charge p residue)
  let table := writePriceBins rows (Array.replicate (2^a+1) 0)
  ⟨table,(4*weights.length+6)*3^weights.length+factors.2+naturalBits factors.1.value,
    products.2+(remainders.2-naturalBits factors.1.value)+
      primes.length*valuationWorkFactor a cap+(2^a+1)⟩

private theorem prime_level_price (weights : List ℤ) (j r a cap : ℕ) (primes : List ℕ)
    (hm : 2*j≤weights.length) (hr : 0<r) (hrj : r≤j) (hd : Distinct (listWeights weights))
    (p : ℕ) (hp : p.Prime) (hpX : p≤2^a) (hq : p∈primes) :
    binValue (primeLevel weights j r a cap primes).prices p =
      min (cap+1) (levelCharge weights.length j r*(levelProducts weights r).1.value.factorization p) := by
  let charge := levelCharge weights.length j r
  let x := (levelProducts weights r).1.value
  let price := fun p => clippedContribution cap charge p (x%primePower p (cap/charge+1))
  have hlength : (primes.map (fun p => (p,primePower p (cap/charge+1)))).length=primes.length := by simp
  have hrm := built_remainders_spec (primes.map (fun p => (p,primePower p (cap/charge+1)))) x
  simp only [hlength,batchedRemainders] at hrm
  simp only [primeLevel,choose_by_division_eq,batchedRemainders]
  change binValue (writePriceBins
    ((remainderPass (buildProducts (exactDepth primes.length)
      (primes.map (fun p => (p,primePower p (cap/charge+1))))).1
      (x%(buildProducts (exactDepth primes.length)
        (primes.map (fun p => (p,primePower p (cap/charge+1))))).1.value)).1.map
      (fun (p,residue) => (p,clippedContribution cap charge p residue))) (Array.replicate (2^a+1) 0)) p=_
  rw [hrm]
  simp only [List.map_map,Function.comp_def]
  change binValue (writePriceBins (primes.map (fun p => (p,price p))) (Array.replicate (2^a+1) 0)) p=_
  rw [write_price_bins_exact _ _ _ _ (by simpa using Nat.lt_succ_of_le hpX),if_pos hq]
  exact clipped_contribution_exact cap charge p x hp (level_product_nonzero weights r hr hd)
    (level_charge_pos _ _ _ hm hrj)

private def primeThreshold (weights : List ℤ) (cap : ℕ) : ℕ :=
  max 4096 (8*(weights.length+1)*primeMagnitudeBits weights*cap)

def primeWindowDepth (weights : List ℤ) (j : ℕ) : ℕ :=
  Nat.clog 2 (primeThreshold weights (chooseByDivision weights.length j))

private def primeSearchPrice (tables : List PrimeLevelResult) (p : ℕ) : ℕ :=
  (tables.map (fun t => binValue t.prices p)).sum

structure PrimeSearchResult where
  prime : Option ℕ
  directionWork : ℕ
  windowWork : ℕ

/-- Form the dyadic prime window, score its primes in batches, and select the
first passing prime. The costs separate difference products and prime-window work. -/
def selectPassingPrime (weights : List ℤ) (j : ℕ) : PrimeSearchResult :=
  let cap := chooseByDivision weights.length j
  let a := primeWindowDepth weights j
  let pool := sieveWindow a
  let tables := (scoreLevels j).map fun r => primeLevel weights j r a cap pool.1
  let pass := pool.1.find? (fun p => primeSearchPrice tables p≤cap)
  ⟨pass,(tables.map PrimeLevelResult.directionWork).sum+weights.length+j+2,
    pool.2+(tables.map PrimeLevelResult.windowWork).sum+(2*j+5)*(2^a+1)⟩

private theorem clipped_sum_le_iff (cap : ℕ) (xs : List ℕ) :
    (xs.map (min (cap+1))).sum≤cap ↔ xs.sum≤cap := by
  constructor
  · intro h
    have hterm (x : ℕ) (hx : x∈xs) : x≤cap := by
      have hv := List.single_le_sum (l := xs.map (min (cap+1)))
        (fun _ _ => Nat.zero_le _) (min (cap+1) x) (List.mem_map_of_mem hx)
      by_contra! hn
      rw [min_eq_left (Nat.succ_le_of_lt hn)] at hv
      omega
    have he : xs.map (min (cap+1))=xs := by
      conv_rhs => rw [← List.map_id xs]
      exact List.map_congr_left (fun x hx => min_eq_right ((hterm x hx).trans (by omega)))
    rwa [he] at h
  · intro h
    have hh : (xs.map (min (cap+1))).sum≤xs.sum := by
      induction xs with
      | nil => simp
      | cons x rest ih =>
        simp only [List.map_cons,List.sum_cons]
        exact Nat.add_le_add (min_le_right _ _) (ih (by simp at h; omega))
    exact hh.trans h

private theorem prime_search_price_passes (weights : List ℤ) (j a : ℕ) (primes : List ℕ)
    (h : 2*j≤weights.length) (hd : Distinct (listWeights weights)) (p : ℕ)
    (hp : p.Prime) (hpX : p≤2^a) (hpl : p∈primes) :
    primeSearchPrice ((scoreLevels j).map
      (fun r => primeLevel weights j r a (weights.length.choose j) primes)) p≤weights.length.choose j ↔
      primeScore (listWeights weights) j p≤weights.length.choose j := by
  let cap := weights.length.choose j
  let contribution := fun r => levelCharge weights.length j r*(levelProducts weights r).1.value.factorization p
  unfold primeSearchPrice
  simp only [List.map_map,Function.comp_def]
  have he : (scoreLevels j).map (fun r => binValue (primeLevel weights j r a cap primes).prices p)=
      ((scoreLevels j).map contribution).map (min (cap+1)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro r hr
    obtain ⟨hr0,hrj⟩ := (score_levels_mem j r).mp hr
    exact prime_level_price weights j r a cap primes h hr0 hrj hd p hp hpX hpl
  rw [he,clipped_sum_le_iff,prime_score_by_levels weights j p hd]

def primeExpansion (weights : List ℤ) : ℕ :=
  2*(4096+8*(weights.length+1)*primeMagnitudeBits weights)

private theorem prime_window_depth_contract (weights : List ℤ) (j : ℕ) (hK : 0<weights.length.choose j) :
    let a := primeWindowDepth weights j
    12≤a ∧ 8*(weights.length+1)*primeMagnitudeBits weights*weights.length.choose j≤2^a ∧
      2^a≤primeExpansion weights*weights.length.choose j := by
  let K := weights.length.choose j
  let T := 8*(weights.length+1)*primeMagnitudeBits weights
  let x := max 4096 (T*K)
  let a := Nat.clog 2 x
  have ha : 12≤a := by
    have hx : (2:ℕ)^12≤x := le_max_left _ _
    simpa [a,Nat.clog_pow _ _ (by decide : 1<(2:ℕ))] using Nat.clog_mono_right 2 hx
  have hmin : x≤2^a := Nat.le_pow_clog (by decide) _
  have hpred : (2:ℕ)^a.pred<x := Nat.pow_pred_clog_lt_self (by decide)
    ((by decide : 1<4096).trans_le (le_max_left _ _))
  have hmax : 2^a≤2*x := by
    have he : a.pred+1=a := Nat.succ_pred_eq_of_pos (by omega)
    have hp : 2^a=(2:ℕ)^a.pred*2 := by
      calc
        _ = (2:ℕ)^(a.pred+1) := congrArg (fun k : ℕ => (2:ℕ)^k) he.symm
        _ = _ := pow_succ _ _
    rw [hp,Nat.mul_comm 2 x]
    exact Nat.mul_le_mul_right _ hpred.le
  have hx : x≤(4096+T)*K := by
    apply max_le
    · exact (by simpa using Nat.mul_le_mul_left 4096 (Nat.succ_le_of_lt hK) :
        4096≤4096*K).trans (Nat.mul_le_mul_right _ (by omega))
    · exact Nat.mul_le_mul_right _ (by omega)
  simp only [primeWindowDepth,choose_by_division_eq]
  change 12≤a ∧ T*K≤2^a ∧ 2^a≤2*(4096+T)*K
  exact ⟨ha,(le_max_right _ _).trans hmin,
    hmax.trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hx)⟩

private theorem window_member_prime (a p : ℕ) (h : p∈primeWindow a) : p.Prime ∧ p≤2^a := by
  have h' := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1)
  exact ⟨h'.2,Nat.le_of_lt_succ (Finset.mem_range.mp h'.1)⟩

/-- Executable selection returns a passing prime in the certified window.
Its lower size bound follows from the already verified sphere certificate. -/
theorem select_passing_prime_spec (weights : List ℤ) (j : ℕ) (h : 2*j≤weights.length)
    (distinct : Distinct (listWeights weights)) :
    ∃ p, (selectPassingPrime weights j).prime=some p ∧ p.Prime ∧
      weights.length.choose j≤2*p ∧ p≤primeExpansion weights*weights.length.choose j ∧
      primeScore (listWeights weights) j p≤weights.length.choose j := by
  let K := weights.length.choose j
  let a := primeWindowDepth weights j
  let primes := (sieveWindow a).1
  let tables := (scoreLevels j).map fun r => primeLevel weights j r a K primes
  have hK : 0<K := Nat.choose_pos (by omega)
  obtain ⟨ha,hsize,hX⟩ := prime_window_depth_contract weights j hK
  have hm (d : Fin weights.length → ℤ) (hd : d∈ternaryLayerDirections j) :
      (score (listWeights weights) d).natAbs<2^primeMagnitudeBits weights :=
    (list_score_abs_le weights d (ternary_direction_facts hd).1).trans_lt (natural_fits_bits _)
  obtain ⟨q,hq,prime,pass⟩ := passing_prime_in_window (listWeights weights) j
    (primeMagnitudeBits weights) a (by simpa only [Fintype.card_fin] using h) ha hm
    (by simpa only [Fintype.card_fin] using hsize)
  have hqm : q∈primes := (sieve_window_mem a q ha).mpr hq
  have hqp : primeSearchPrice tables q≤K :=
    (prime_search_price_passes weights j a primes h distinct q prime
      (window_member_prime a q hq).2 hqm).mpr (by simpa only [Fintype.card_fin] using pass)
  let pred := fun q => decide (primeSearchPrice tables q≤K)
  have hsome : (primes.find? pred).isSome := List.find?_isSome.mpr ⟨q,hqm,by exact decide_eq_true hqp⟩
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp hsome
  have hpm : p∈primes := List.mem_of_find?_eq_some hp
  have hpw := (sieve_window_mem a p ha).mp hpm
  obtain ⟨hpPrime,hpX⟩ := window_member_prime a p hpw
  have hpass : primeSearchPrice tables p≤K := by
    have hpred : pred p := List.find?_some hp
    exact of_decide_eq_true hpred
  have hb := (prime_search_price_passes weights j a primes h distinct p hpPrime hpX hpm).mp
    hpass
  letI : NeZero p := ⟨hpPrime.ne_zero⟩
  have hs := certified_prime_support (listWeights weights) j p hpPrime distinct
    (by simpa only [Fintype.card_fin] using hb) (fun _ => false)
  have hcard : ((sphere (fun _ : Fin weights.length => false) j).image
        (fun x => (weight (listWeights weights) x:ZMod p))).card≤p := by
    simpa only [ZMod.card] using Finset.card_le_univ
      ((sphere (fun _ : Fin weights.length => false) j).image
        (fun x => (weight (listWeights weights) x:ZMod p)))
  have hl : K≤2*p := (by simpa only [Fintype.card_fin] using hs :
    K≤2*((sphere (fun _ : Fin weights.length => false) j).image
      (fun x => (weight (listWeights weights) x:ZMod p))).card).trans (Nat.mul_le_mul_left _ hcard)
  refine ⟨p,?_,hpPrime,hl,hpX.trans hX,hb⟩
  simpa only [selectPassingPrime,choose_by_division_eq] using hp

private theorem exact_depth_le_of_length {size depth : ℕ} (h : size+1≤2^depth) :
    exactDepth size≤depth := Nat.clog_le_of_le_pow h

private theorem direction_depth_bound (weights : List ℤ) (r : ℕ) :
    exactDepth (levelFactors weights r).length≤2*weights.length+1 := by
  apply exact_depth_le_of_length
  have h := (level_length_le weights r).trans (Nat.pow_le_pow_left (by decide : 3≤4) weights.length)
  rw [show (4:ℕ)=2^2 by decide,← pow_mul] at h
  have ha := Nat.one_le_pow (2*weights.length) 2 (by decide)
  rw [pow_succ]
  omega

private def directionLevelFactor (m β : ℕ) : ℕ := 4*m+7+(3*(2*m+1)+2)*β

private theorem prime_level_direction_work (weights : List ℤ) (j r a cap : ℕ) (primes : List ℕ) :
    (primeLevel weights j r a cap primes).directionWork≤
      directionLevelFactor weights.length (primeMagnitudeBits weights)*3^weights.length := by
  let ys := levelFactors weights r
  let tree := levelProducts weights r
  let β := primeMagnitudeBits weights
  let m := weights.length
  obtain ⟨hv,hl,hw⟩ := level_products_spec weights r
  have hb : tree.1.bits=leafVolume ys :=
    (product_tree_facts _ hv).2.trans (congrArg leafVolume hl)
  have hx : naturalBits tree.1.value≤leafVolume ys+1 := by
    apply natural_bits_le (by omega)
    have he := product_tree_fits _ hv
    change tree.1.value≤2^tree.1.bits at he
    rw [hb] at he
    have hpos : 0<(2:ℕ)^leafVolume ys := by positivity
    rw [pow_succ]
    omega
  have hd := direction_depth_bound weights r
  have hwork : tree.2≤(3*(2*m+1)+1)*leafVolume ys :=
    hw.trans (Nat.mul_le_mul_right _ (by dsimp [m]; omega))
  have hvol := level_factor_volume weights r
  change _≤3^m*β at hvol
  change (4*m+6)*3^m+tree.2+naturalBits tree.1.value≤_
  calc
    _ ≤ (4*m+6)*3^m+(3*(2*m+1)+1)*leafVolume ys+(leafVolume ys+1) :=
      Nat.add_le_add (Nat.add_le_add_left hwork _) hx
    _ = (4*m+6)*3^m+(3*(2*m+1)+2)*leafVolume ys+1 := by ring
    _ ≤ (4*m+6)*3^m+(3*(2*m+1)+2)*(3^m*β)+3^m :=
      Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ hvol) _)
        (Nat.one_le_pow _ _ (by decide))
    _ = _ := by unfold directionLevelFactor; ring

private def modulusBitCap (a cap : ℕ) : ℕ := (a+1)*(cap+1)+1

private theorem modulus_operand_fits (a cap charge p : ℕ) (hp : p≤2^a) :
    naturalBits (primePower p (cap/charge+1))≤modulusBitCap a cap := by
  rw [prime_power_exact]
  have he : cap/charge+1≤cap+1 := by have := Nat.div_le_self cap charge; omega
  have h := Nat.pow_le_pow_left hp (cap/charge+1)
  rw [← pow_mul] at h
  have h' : p^(cap/charge+1)≤2^((a+1)*(cap+1)) :=
    h.trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul (Nat.le_succ a) he))
  apply natural_bits_le (by unfold modulusBitCap; omega)
  exact h'.trans_lt (Nat.pow_lt_pow_right (by decide) (by unfold modulusBitCap; omega))

private theorem valuation_probe_capacity (a cap charge p : ℕ) (hp : p≤2^a)
    (i : ℕ) (hi : i≤cap/charge+1) :
    naturalBits (primePower p i)≤modulusBitCap a cap := by
  rw [prime_power_exact]
  have h := Nat.pow_le_pow_left hp i
  rw [← pow_mul] at h
  have hh : i≤cap+1 := hi.trans (Nat.succ_le_succ (Nat.div_le_self _ _))
  apply natural_bits_le (Nat.succ_pos _)
  exact h.trans_lt (Nat.pow_lt_pow_right (by decide)
    ((Nat.mul_le_mul (Nat.le_succ a) hh).trans_lt (Nat.lt_succ_self _)))

private def windowLevelFactor (a cap : ℕ) : ℕ :=
  (7*(a+2)+3)*modulusBitCap a cap+valuationWorkFactor a cap+1

private theorem prime_level_window_work (weights : List ℤ) (j r a cap : ℕ) (primes : List ℕ)
    (hX : primes.length≤2^a+1) (hp : ∀ p∈primes, p≤2^a) :
    (primeLevel weights j r a cap primes).windowWork≤(2^a+1)*windowLevelFactor a cap := by
  let charge := chooseByDivision (weights.length-2*r) (j-r)
  let xs := primes.map (fun p => (p,primePower p (cap/charge+1)))
  let N := 2^a+1
  let d := exactDepth primes.length
  let x := (levelProducts weights r).1.value
  let tree := buildProducts d xs
  have hl : xs.length=primes.length := List.length_map ..
  have hd : d≤a+2 := by
    apply exact_depth_le_of_length
    have hx : 1≤(2:ℕ)^a := Nat.one_le_pow _ _ (by decide)
    rw [pow_add]
    norm_num
    omega
  obtain ⟨_,_,hw⟩ := build_products_spec d xs (by rw [hl]; exact (exact_depth_fits _).le)
  change tree.2≤_ at hw
  have hrem := built_remainders_work xs x
  rw [hl] at hrem
  change (batchedRemainders tree.1 x).2≤naturalBits x+(4*d+2)*leafVolume xs at hrem
  have htotal : tree.2+((batchedRemainders tree.1 x).2-naturalBits x)≤
      (7*(a+2)+3)*leafVolume xs := by
    have hsub : (batchedRemainders tree.1 x).2-naturalBits x≤(4*d+2)*leafVolume xs := by omega
    calc
      _ ≤ (3*d+1)*leafVolume xs+(4*d+2)*leafVolume xs := Nat.add_le_add hw hsub
      _ = (7*d+3)*leafVolume xs := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hvol : leafVolume xs≤N*modulusBitCap a cap := by
    unfold leafVolume
    have h := map_sum_le_const xs (fun row => naturalBits row.2) (modulusBitCap a cap) (by
      intro row hr
      obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hr
      exact modulus_operand_fits a cap charge p (hp p hp'))
    rw [hl] at h
    exact h.trans (Nat.mul_le_mul_right _ hX)
  change tree.2+((batchedRemainders tree.1 x).2-naturalBits x)+primes.length*valuationWorkFactor a cap+
    N≤_
  calc
    _ ≤ (7*(a+2)+3)*(N*modulusBitCap a cap)+N*valuationWorkFactor a cap+N :=
      Nat.add_le_add_right (Nat.add_le_add
        (htotal.trans (Nat.mul_le_mul_left _ hvol)) (Nat.mul_le_mul_right _ hX)) _
    _ = _ := by unfold windowLevelFactor; ring

private def primeDirectionFactor (m β j : ℕ) : ℕ :=
  j*directionLevelFactor m β+m+j+2

private def primeWindowFactor (a cap j : ℕ) : ℕ :=
  4*a+3+j*windowLevelFactor a cap+2*j+5

/-- Counted work of the complete prime search. The two terms separate the
ternary-difference products and the work indexed by primes in the window. -/
theorem select_passing_prime_work (weights : List ℤ) (j : ℕ) (hm : 2*j≤weights.length) :
    let result := selectPassingPrime weights j
    let a := primeWindowDepth weights j
    let K := weights.length.choose j
    result.directionWork≤primeDirectionFactor weights.length (primeMagnitudeBits weights) j*3^weights.length ∧
    result.windowWork≤primeWindowFactor a K j*(2^a+1) := by
  let a := primeWindowDepth weights j
  let K := weights.length.choose j
  let primes := (sieveWindow a).1
  let tables := (scoreLevels j).map (fun r => primeLevel weights j r a K primes)
  have ha := (prime_window_depth_contract weights j (Nat.choose_pos (by omega))).1
  have hp : ∀ p∈primes, p≤2^a := fun p hp =>
    (window_member_prime a p ((sieve_window_mem a p ha).mp hp)).2
  have hplen : primes.length≤2^a+1 := by
    unfold primes sieveWindow
    simpa only [List.length_range] using
      List.length_filter_le _ (List.range (2^a+1))
  have hlen : tables.length=j := by simp [tables,scoreLevels]
  have hdir := map_sum_le_const tables PrimeLevelResult.directionWork
    (directionLevelFactor weights.length (primeMagnitudeBits weights)*3^weights.length) (by
      intro t ht
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp ht
      exact prime_level_direction_work weights j r a K primes)
  have hwin := map_sum_le_const tables PrimeLevelResult.windowWork
    ((2^a+1)*windowLevelFactor a K) (by
      intro t ht
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp ht
      exact prime_level_window_work weights j r a K primes hplen hp)
  rw [hlen] at hdir hwin
  have hsw := sieve_window_work a
  have hN : 1≤(3:ℕ)^weights.length := Nat.one_le_pow _ _ (by decide)
  simp only [selectPassingPrime,choose_by_division_eq]
  constructor
  · change (tables.map PrimeLevelResult.directionWork).sum+weights.length+j+2≤_
    calc
      _ ≤ j*(directionLevelFactor weights.length (primeMagnitudeBits weights)*3^weights.length)+
          (weights.length+j+2)*3^weights.length := by
        have hlin := Nat.mul_le_mul_left (weights.length+j+2) hN
        omega
      _ = _ := by unfold primeDirectionFactor; ring
  · change (sieveWindow a).2+(tables.map PrimeLevelResult.windowWork).sum+(2*j+5)*(2^a+1)≤_
    calc
      _ ≤ (4*a+3)*(2^a+1)+j*((2^a+1)*windowLevelFactor a K)+(2*j+5)*(2^a+1) := by omega
      _ = _ := by unfold primeWindowFactor; ring

private def normalizedWindowFactor (a cap j : ℕ) : ℕ :=
  let d := exactDepth (cap+1)
  4*a+8+3*j+j*((7*(a+2)+3)+(2*d+4)*(d+2))*(2*a+3)

private theorem prime_window_factor_scaled (a K j : ℕ) (hK : 1≤K) :
    primeWindowFactor a K j≤normalizedWindowFactor a K j*K := by
  let d := exactDepth (K+1)
  let edge := (7*(a+2)+3)+(2*d+4)*(d+2)
  have hb : modulusBitCap a K≤(2*a+3)*K := by
    unfold modulusBitCap
    have hh := Nat.mul_le_mul_left (a+1) (show K+1≤2*K by omega)
    nlinarith
  calc
    _ = (4*a+8+3*j)+j*edge*modulusBitCap a K := by
      unfold primeWindowFactor windowLevelFactor valuationWorkFactor edge d modulusBitCap
      ring
    _ ≤ (4*a+8+3*j)*K+(j*edge)*((2*a+3)*K) :=
      Nat.add_le_add (by simpa using Nat.mul_le_mul_left (4*a+8+3*j) hK)
        (Nat.mul_le_mul_left _ hb)
    _ = _ := by unfold normalizedWindowFactor edge d; ring

private def primeStageOverhead (weights : List ℤ) (j : ℕ) (allowance : ℝ) : ℝ :=
  (1+allowance)*max
    (primeDirectionFactor weights.length (primeMagnitudeBits weights) j:ℝ)
    ((primeExpansion weights+1)*normalizedWindowFactor (primeWindowDepth weights j)
      (weights.length.choose j) j:ℕ)

/-- The verified difference-product and prime-window bounds fit the two prime
stages. The allowance accounts for fast arithmetic per bit of operand capacity. -/
theorem executable_prime_stage_contract (n : ℕ) (weights : List ℤ) (allowance : ℝ)
    (ha : 0≤allowance) (hm : weights.length=prefixLength n) :
    let m := prefixLength n
    let j := layerRadius m
    let search := selectPassingPrime weights j
    (1+allowance)*search.directionWork≤primeStageOverhead weights j allowance*draftStageVolume n 0 ∧
    (1+allowance)*search.windowWork≤primeStageOverhead weights j allowance*draftStageVolume n 1 := by
  let m := prefixLength n
  let j := layerRadius m
  let K := m.choose j
  let search := selectPassingPrime weights j
  let a := primeWindowDepth weights j
  have hj : 2*j≤m := by unfold j layerRadius; omega
  have hK : 0<K := draft_choose_pos n
  have hK' : 0<weights.length.choose j := by simpa only [hm] using hK
  obtain ⟨hd,hw⟩ := select_passing_prime_work weights j (by simpa only [hm] using hj)
  obtain ⟨_,_,hX⟩ := prime_window_depth_contract weights j hK'
  have hv₀ : draftStageVolume n 0=(3:ℝ)^m := by
    change (2:ℝ)^((m:ℝ)*log2 3)=(3:ℝ)^m
    rw [mul_comm,Real.rpow_mul (by norm_num),two_rpow_log2 (by norm_num),Real.rpow_natCast]
  have hv₁ : draftStageVolume n 1=(K:ℝ)^2 := by
    change (2:ℝ)^(2*log2 K)=(K:ℝ)^2
    rw [mul_comm,Real.rpow_mul (by norm_num),two_rpow_log2 (by exact_mod_cast hK),
      Real.rpow_two]
  let cd := primeDirectionFactor weights.length (primeMagnitudeBits weights) j
  let cw := (primeExpansion weights+1)*normalizedWindowFactor a (weights.length.choose j) j
  have hb₀ : (search.directionWork:ℝ)≤(cd:ℝ)*draftStageVolume n 0 := by
    rw [hv₀]
    change search.directionWork≤cd*3^weights.length at hd
    rw [hm] at hd
    exact_mod_cast hd
  have hb₁ : (search.windowWork:ℝ)≤(cw:ℝ)*draftStageVolume n 1 := by
    have hs : 2^a+1≤(primeExpansion weights+1)*weights.length.choose j := by
      rw [Nat.add_mul,Nat.one_mul]
      exact Nat.add_le_add hX (Nat.succ_le_of_lt hK')
    have hcoef := prime_window_factor_scaled a (weights.length.choose j) j (Nat.succ_le_of_lt hK')
    have hr : search.windowWork≤cw*(weights.length.choose j)^2 := by
      calc
        _ ≤ primeWindowFactor a (weights.length.choose j) j*(2^a+1) := hw
        _ ≤ (normalizedWindowFactor a (weights.length.choose j) j*weights.length.choose j)*
            ((primeExpansion weights+1)*weights.length.choose j) := Nat.mul_le_mul hcoef hs
        _ = _ := by unfold cw; ring
    rw [hv₁]
    exact_mod_cast (show search.windowWork≤cw*K^2 by simpa only [hm] using hr)
  constructor
  · calc
      _ ≤ (1+allowance)*((cd:ℝ)*draftStageVolume n 0) :=
        mul_le_mul_of_nonneg_left hb₀ (by positivity)
      _ ≤ (1+allowance)*(max (cd:ℝ) (cw:ℝ)*draftStageVolume n 0) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (draft_stage_volume_nonneg n _)) (by positivity)
      _ = _ := by unfold primeStageOverhead cd cw a j; ring
  · calc
      _ ≤ (1+allowance)*((cw:ℝ)*draftStageVolume n 1) :=
        mul_le_mul_of_nonneg_left hb₁ (by positivity)
      _ ≤ (1+allowance)*(max (cd:ℝ) (cw:ℝ)*draftStageVolume n 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (draft_stage_volume_nonneg n _)) (by positivity)
      _ = _ := by unfold primeStageOverhead cd cw a j; ring

/-- The default is used only outside the proved passing-prime search conditions. -/
def PrimeSearchResult.modulus (search : PrimeSearchResult) : ℕ := max 1 (search.prime.getD 1)

private theorem prime_search_modulus_pos (search : PrimeSearchResult) : 0<search.modulus :=
  (by decide : 0<1).trans_le (le_max_left _ _)

private theorem prime_search_modulus_eq (search : PrimeSearchResult) (p : ℕ)
    (h : search.prime=some p) (hp : p.Prime) : search.modulus=p := by
  simp [PrimeSearchResult.modulus,h,max_eq_right hp.one_lt.le]

private theorem selected_modulus_certificate (weights : List ℤ) (j : ℕ) (h : 2*j≤weights.length)
    (hd : Distinct (listWeights weights)) :
    let p := (selectPassingPrime weights j).modulus
    p.Prime ∧ weights.length.choose j≤2*p ∧
      p≤primeExpansion weights*weights.length.choose j ∧
      primeScore (listWeights weights) j p≤weights.length.choose j := by
  obtain ⟨p,hp,hprime,hl,hu,hpass⟩ := select_passing_prime_spec weights j h hd
  rw [prime_search_modulus_eq _ _ hp hprime]
  exact ⟨hprime,hl,hu,hpass⟩

private theorem draft_choose_ge_two (n : ℕ) (hn : 17≤n) :
    2≤(prefixLength n).choose (layerRadius (prefixLength n)) := by
  let m := prefixLength n
  let j := layerRadius m
  obtain ⟨hj,_,_,_⟩ := draft_parameters_rounding n hn
  have hpos : 0<j := hj
  have hlt : j+1≤m := by unfold j layerRadius at hpos ⊢; omega
  have he : (j+1).choose j=j+1 := by
    have ht := Nat.choose_symm (Nat.le_succ j)
    change (j+1).choose (j+1-j)=(j+1).choose j at ht
    rw [show j+1-j=1 by omega,Nat.choose_one_right] at ht
    exact ht.symm
  calc
    2 ≤ j+1 := by omega
    _ = (j+1).choose j := he.symm
    _ ≤ _ := Nat.choose_le_choose _ hlt

/-- Use the prime returned by the executable selector to run the cover and join. -/
def solveAutoExact (n : ℕ) (s : ExactSplit) (target : ℤ) : Option ExactWitness × ℕ :=
  let j := layerRadius (prefixLength n)
  let search := selectPassingPrime s.prefixWeights j
  letI : NeZero search.modulus := ⟨(prime_search_modulus_pos search).ne'⟩
  solveGreedyExact (p := search.modulus) s j target

theorem solve_auto_exact_spec (n : ℕ) (hn : 17≤n) (s : ExactSplit) (target : ℤ)
    (hm : s.prefixWeights.length=prefixLength n) (distinct : Distinct s.weights) :
    let ans := (solveAutoExact n s target).1
    (∀ w, ans=some w → ValidExactWitness s w ∧ w.weight s=target) ∧
    (ans=none ↔ ¬∃ w, ValidExactWitness s w ∧ w.weight s=target) := by
  let m := prefixLength n
  let j := layerRadius m
  let search := selectPassingPrime s.prefixWeights j
  letI : NeZero search.modulus := ⟨(prime_search_modulus_pos search).ne'⟩
  have hj : 2*j≤s.prefixWeights.length := by rw [hm]; unfold j layerRadius; omega
  obtain ⟨hp,_,_,hscore⟩ := selected_modulus_certificate s.prefixWeights j hj
    (distinct_prefix_of_distinct s distinct)
  exact solve_greedy_exact_spec (p := search.modulus) s j target hp
    (by simpa only [hm] using draft_choose_ge_two n hn) distinct hscore

/-- The counted runtime of prime selection and all subsequent executable
stages. The two prime charges are paid in stages 0 and 1. -/
theorem auto_exact_runtime_envelope (n : ℕ) (hn : 17≤n) (s : ExactSplit) (target : ℤ)
    (distinct : Distinct s.weights) (baseCost : Fin 6 → ℝ) (baseOverhead allowance : ℝ)
    (hb : 0≤baseOverhead) (ha : 0≤allowance)
    (contract : ∀ i, baseCost i≤baseOverhead*draftStageVolume n i) :
    let m := prefixLength n
    let j := layerRadius m
    let ℓ := outsideLeft n m j
    let search := selectPassingPrime s.prefixWeights j
    let p := search.modulus
    letI : NeZero p := ⟨(prime_search_modulus_pos search).ne'⟩
    let factor := primeExpansion s.prefixWeights
    let constructed := greedyHammingCover (p := p) s.prefixWeights j
    let cover := constructed.residues
    let run := runPackedBuckets s.bucket j (finiteResidue target) cover
    let leftHist := run.histograms.1
    let rightHist := run.histograms.2
    let c : ℝ := cover.length
    let dL : ℝ := residueBucketDepth p 0
    let dR : ℝ := residueBucketDepth p j
    let probes := max (dL+2+(dL+4)*c) (dR+2+(dR+4)*c)
    let hist := max 6 ((factor:ℝ)*bucketHistogramStageFactor p s.bucket j allowance)
    let exactWork := 2*c*(exactStageFactor n cover.length:ℝ)
    let coverWork := greedyCoverStageFactor m j p factor allowance
    let primeWork := primeStageOverhead s.prefixWeights j allowance
    s.bucket.leftOuter.length+s.bucket.leftInner.length=m+ℓ →
    s.outerPrefix.length+s.innerPrefix.length=m →
    m+ℓ+(s.rightOuterOutside.length+s.rightInnerOutside.length)=n →
    ((binaryRecords s.bucket.leftOuter).1.length:ℝ)≤draftStageVolume n 3 →
    ((binaryRecords s.bucket.leftInner).1.length:ℝ)≤draftStageVolume n 3 →
    ((rightPartialRecords s.outerPrefix s.rightOuterOutside j).1.length:ℝ)≤draftStageVolume n 4 →
    ((rightPartialRecords s.innerPrefix s.rightInnerOutside j).1.length:ℝ)≤draftStageVolume n 4 →
    (∑ i : Fin 6, baseCost i)+(1+allowance)*(search.directionWork+search.windowWork)+
      (constructed.visits:ℝ)+allowance*constructed.operandBits+
      leftHist.rowVisits+rightHist.rowVisits+leftHist.digitWork+rightHist.digitWork+
      allowance*(leftHist.operandBits+rightHist.operandBits)+
      run.result.rotationVisits+run.result.left.2+run.result.right.2+(solveAutoExact n s target).2≤
      6144*(baseOverhead+primeWork+coverWork+exactWork+hist+
        ((factor:ℝ)+1)*(c+1)+probes+4*c)*((m:ℝ)+1)^2*(2:ℝ)^((432838/1000000:ℝ)*n) := by
  dsimp only
  intro hleft hprefix hright hl₁ hl₂ hr₁ hr₂
  let m := prefixLength n
  let j := layerRadius m
  let search := selectPassingPrime s.prefixWeights j
  let p := search.modulus
  letI : NeZero p := ⟨(prime_search_modulus_pos search).ne'⟩
  let factor := primeExpansion s.prefixWeights
  let overhead := primeStageOverhead s.prefixWeights j allowance
  let dWork : ℝ := (1+allowance)*search.directionWork
  let wWork : ℝ := (1+allowance)*search.windowWork
  let extra : Fin 6 → ℝ := ![dWork,wWork,0,0,0,0]
  let cost (i : Fin 6) := baseCost i+extra i
  have hm : s.prefixWeights.length=m := by simpa [ExactSplit.prefixWeights] using hprefix
  have hj : 2*j≤s.prefixWeights.length := by rw [hm]; unfold j layerRadius; omega
  obtain ⟨_,hl,hu,_⟩ := selected_modulus_certificate s.prefixWeights j hj
    (distinct_prefix_of_distinct s distinct)
  rw [hm] at hl hu
  obtain ⟨hc₀,hc₁⟩ := executable_prime_stage_contract n s.prefixWeights allowance ha hm
  have ho : 0≤overhead := by unfold overhead primeStageOverhead; positivity
  have he (i : Fin 6) : extra i≤overhead*draftStageVolume n i := by
    fin_cases i <;> simp [extra] <;>
      first | exact hc₀ | exact hc₁ | exact mul_nonneg ho (draft_stage_volume_nonneg n _)
  have hc (i : Fin 6) : cost i≤(baseOverhead+overhead)*draftStageVolume n i := by
    rw [add_mul]
    exact add_le_add (contract i) (he i)
  have hs : (∑ i : Fin 6, cost i)=(∑ i : Fin 6, baseCost i)+dWork+wWork := by
    simp [cost,Finset.sum_add_distrib,Fin.sum_univ_succ,extra]
    ring
  have h := greedy_exact_runtime_envelope (p := p) n factor hn s target cost
    (baseOverhead+overhead) allowance (add_nonneg hb ho) ha hc
    hl hu hleft hprefix hright hl₁ hl₂ hr₁ hr₂
  rw [hs] at h
  convert h using 1
  dsimp [dWork,wWork,solveAutoExact,j,m,p,search]
  ring


/-! Executable split and list-generation costs for the complete solver. -/

private def draftCut {α : Type} : ℕ → List α → List α × List α × ℕ
  | 0, xs => ([],xs,0)
  | _+1, [] => ([],[],0)
  | k+1, x::xs =>
    let rest := draftCut k xs
    (x::rest.1,rest.2.1,rest.2.2+1)

private theorem draft_cut_spec {α : Type} (k : ℕ) (xs : List α) :
    let cut := draftCut k xs
    cut.1 ++ cut.2.1 = xs ∧
    cut.1.length = min k xs.length ∧ cut.2.1.length = xs.length-k ∧
    cut.2.2 = min k xs.length := by
  induction k generalizing xs with
  | zero => simp [draftCut]
  | succ k ih =>
    cases xs with
    | nil => simp [draftCut]
    | cons x xs =>
      obtain ⟨ha,hb,hc,hd⟩ := ih xs
      simp [draftCut,ha,hb,hc,hd,Nat.succ_min_succ,Nat.succ_sub_succ_eq_sub]

/-- Split the input in its original order into two left blocks (prefix then
outside) and two right outside blocks. The count includes the length scan,
binomial recurrence, fixed parameter operations and the five list cuts. -/
def buildDraftSplit (weights : List ℤ) : ExactSplit × ℕ :=
  let n := weights.length
  let m := prefixLength n
  let j := layerRadius m
  let ℓ := (n-2*m+(chooseByDivision m j).log2+j)/2
  let a := draftCut (m/2) weights
  let b := draftCut ((ℓ+1)/2) a.2.1
  let c := draftCut (m-m/2) b.2.1
  let d := draftCut (ℓ-(ℓ+1)/2) c.2.1
  let e := draftCut ((n-m-ℓ)/2) d.2.1
  (⟨a.1,c.1,b.1,d.1,e.1,e.2.1⟩,n+3*j+20+a.2.2+b.2.2+c.2.2+d.2.2+e.2.2)

private theorem draft_split_parameters (n : ℕ) :
    let m := prefixLength n
    let j := layerRadius m
    let ℓ := outsideLeft n m j
    2*m≤n ∧ 2*j≤m ∧ m+ℓ≤n := by
  dsimp only
  let m := prefixLength n
  let j := layerRadius m
  have hm : 2*m≤n := by unfold m prefixLength; omega
  have hj : 2*j≤m := by unfold j layerRadius; omega
  have hK : 0<m.choose j := Nat.choose_pos (by omega)
  have hlog : (m.choose j).log2≤m := by
    by_contra! h
    have hlarge := (Nat.le_log2 hK.ne').mp (show m+1≤(m.choose j).log2 by omega)
    have hsmall := Nat.choose_le_two_pow m j
    rw [pow_succ] at hlarge
    have hpos : 0<(2:ℕ)^m := by positivity
    omega
  refine ⟨hm,hj,?_⟩
  change m+(n-2*m+(m.choose j).log2+j)/2≤n
  omega

/-- The executable layout preserves the order and has the exact requested
block lengths. All scans and parameter steps fit a linear word-work budget. -/
theorem build_draft_split_spec (weights : List ℤ) :
    let n := weights.length
    let m := prefixLength n
    let ℓ := outsideLeft n m (layerRadius m)
    let r := n-m-ℓ
    let out := buildDraftSplit weights
    let s := out.1
    s.bucket.leftOuter ++ (s.bucket.leftInner ++
      (s.rightOuterOutside ++ s.rightInnerOutside)) = weights ∧
    s.outerPrefix.length=m/2 ∧ s.innerPrefix.length=m-m/2 ∧
    s.leftOuterOutside.length=(ℓ+1)/2 ∧ s.leftInnerOutside.length=ℓ-(ℓ+1)/2 ∧
    s.rightOuterOutside.length=r/2 ∧ s.rightInnerOutside.length=r-r/2 ∧
    out.2≤3*n+20 := by
  let n := weights.length
  let m := prefixLength n
  let j := layerRadius m
  let ℓ := outsideLeft n m j
  let r := n-m-ℓ
  obtain ⟨hm,hj,hfit⟩ := draft_split_parameters n
  change 2*m≤n at hm
  change 2*j≤m at hj
  change m+ℓ≤n at hfit
  let a := draftCut (m/2) weights
  let b := draftCut ((ℓ+1)/2) a.2.1
  let c := draftCut (m-m/2) b.2.1
  let d := draftCut (ℓ-(ℓ+1)/2) c.2.1
  let e := draftCut (r/2) d.2.1
  obtain ⟨aa,ab,ac,ad⟩ := draft_cut_spec (m/2) weights
  obtain ⟨ba,bb,bc,bd⟩ := draft_cut_spec ((ℓ+1)/2) a.2.1
  obtain ⟨ca,cb,cc,cd⟩ := draft_cut_spec (m-m/2) b.2.1
  obtain ⟨da,db,dc,dd⟩ := draft_cut_spec (ℓ-(ℓ+1)/2) c.2.1
  obtain ⟨ea,eb,ec,ed⟩ := draft_cut_spec (r/2) d.2.1
  change a.1++a.2.1=weights at aa
  change b.1++b.2.1=a.2.1 at ba
  change c.1++c.2.1=b.2.1 at ca
  change d.1++d.2.1=c.2.1 at da
  change e.1++e.2.1=d.2.1 at ea
  change a.2.1.length=n-m/2 at ac
  change b.2.1.length=a.2.1.length-(ℓ+1)/2 at bc
  change c.2.1.length=b.2.1.length-(m-m/2) at cc
  change d.2.1.length=c.2.1.length-(ℓ-(ℓ+1)/2) at dc
  change e.2.1.length=d.2.1.length-r/2 at ec
  change a.1.length=min (m/2) n at ab
  change b.1.length=min ((ℓ+1)/2) a.2.1.length at bb
  change c.1.length=min (m-m/2) b.2.1.length at cb
  change d.1.length=min (ℓ-(ℓ+1)/2) c.2.1.length at db
  change e.1.length=min (r/2) d.2.1.length at eb
  change a.2.2=min (m/2) n at ad
  change b.2.2=min ((ℓ+1)/2) a.2.1.length at bd
  change c.2.2=min (m-m/2) b.2.1.length at cd
  change d.2.2=min (ℓ-(ℓ+1)/2) c.2.1.length at dd
  change e.2.2=min (r/2) d.2.1.length at ed
  have hr : r=n-m-ℓ := rfl
  simp only [buildDraftSplit,choose_by_division_eq]
  change (a.1++b.1)++((c.1++d.1)++(e.1++e.2.1))=weights ∧
    a.1.length=m/2 ∧ c.1.length=m-m/2 ∧ b.1.length=(ℓ+1)/2 ∧
    d.1.length=ℓ-(ℓ+1)/2 ∧ e.1.length=r/2 ∧ e.2.1.length=r-r/2 ∧
    n+3*j+20+a.2.2+b.2.2+c.2.2+d.2.2+e.2.2≤3*n+20
  refine ⟨?_,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
  rw [List.append_assoc,List.append_assoc,ea,da,ca,ba,aa]

private theorem draft_left_exponent (n k : ℕ)
    (hk : 2*k≤prefixLength n+outsideLeft n (prefixLength n) (layerRadius (prefixLength n))+2) :
    (2:ℝ)^k≤draftStageVolume n 3 := by
  have h : (2:ℝ)*(k:ℝ)≤(prefixLength n:ℝ)+
      (outsideLeft n (prefixLength n) (layerRadius (prefixLength n)):ℝ)+2 := by exact_mod_cast hk
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
  change (k:ℝ)≤((prefixLength n:ℝ)+
      (outsideLeft n (prefixLength n) (layerRadius (prefixLength n)):ℝ))/2+1
  linarith

private theorem draft_right_exponent (n k : ℕ)
    (hk : let m := prefixLength n; let j := layerRadius m; let ℓ := outsideLeft n m j
      2*k≤m+2*j+(n-m-ℓ)+2) :
    (2:ℝ)^k≤draftStageVolume n 4 := by
  let m := prefixLength n
  let j := layerRadius m
  let ℓ := outsideLeft n m j
  obtain ⟨_,_,hfit⟩ := draft_split_parameters n
  change m+ℓ≤n at hfit
  have hm : m≤n := by omega
  have hℓ : ℓ≤n-m := by omega
  have h : (2:ℝ)*(k:ℝ)≤(m:ℝ)+2*(j:ℝ)+(↑(n-m-ℓ):ℝ)+2 := by exact_mod_cast hk
  rw [Nat.cast_sub hℓ,Nat.cast_sub hm] at h
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
  change (k:ℝ)≤(m:ℝ)/2+j+((n:ℝ)-m-ℓ)/2+1
  linarith

/-- Both half-lists on each side meet the analytic stage volumes. -/
theorem build_draft_split_contract (weights : List ℤ) :
    let n := weights.length
    let m := prefixLength n
    let j := layerRadius m
    let ℓ := outsideLeft n m j
    let s := (buildDraftSplit weights).1
    s.bucket.leftOuter.length+s.bucket.leftInner.length=m+ℓ ∧
    s.outerPrefix.length+s.innerPrefix.length=m ∧
    m+ℓ+(s.rightOuterOutside.length+s.rightInnerOutside.length)=n ∧
    (2:ℝ)^s.bucket.leftOuter.length≤draftStageVolume n 3 ∧
    (2:ℝ)^s.bucket.leftInner.length≤draftStageVolume n 3 ∧
    (2:ℝ)^(s.outerPrefix.length+j+s.rightOuterOutside.length)≤draftStageVolume n 4 ∧
    (2:ℝ)^(s.innerPrefix.length+j+s.rightInnerOutside.length)≤draftStageVolume n 4 := by
  dsimp only
  let n := weights.length
  let m := prefixLength n
  let j := layerRadius m
  let ℓ := outsideLeft n m j
  let s := (buildDraftSplit weights).1
  obtain ⟨_,_,hfit⟩ := draft_split_parameters n
  change m+ℓ≤n at hfit
  obtain ⟨_,ha,hb,hc,hd,he,hf,_⟩ := build_draft_split_spec weights
  change s.outerPrefix.length=m/2 at ha
  change s.innerPrefix.length=m-m/2 at hb
  change s.leftOuterOutside.length=(ℓ+1)/2 at hc
  change s.leftInnerOutside.length=ℓ-(ℓ+1)/2 at hd
  change s.rightOuterOutside.length=(n-m-ℓ)/2 at he
  change s.rightInnerOutside.length=n-m-ℓ-(n-m-ℓ)/2 at hf
  have hL : s.bucket.leftOuter.length=s.outerPrefix.length+s.leftOuterOutside.length :=
    List.length_append
  have hR : s.bucket.leftInner.length=s.innerPrefix.length+s.leftInnerOutside.length :=
    List.length_append
  change s.bucket.leftOuter.length+s.bucket.leftInner.length=m+ℓ ∧
    s.outerPrefix.length+s.innerPrefix.length=m ∧
    m+ℓ+(s.rightOuterOutside.length+s.rightInnerOutside.length)=n ∧
    (2:ℝ)^s.bucket.leftOuter.length≤draftStageVolume n 3 ∧
    (2:ℝ)^s.bucket.leftInner.length≤draftStageVolume n 3 ∧
    (2:ℝ)^(s.outerPrefix.length+j+s.rightOuterOutside.length)≤draftStageVolume n 4 ∧
    (2:ℝ)^(s.innerPrefix.length+j+s.rightInnerOutside.length)≤draftStageVolume n 4
  refine ⟨by omega,by omega,by omega,?_,?_,?_,?_⟩
  · exact draft_left_exponent n _ (by change 2*(_ : ℕ)≤m+ℓ+2; omega)
  · exact draft_left_exponent n _ (by change 2*(_ : ℕ)≤m+ℓ+2; omega)
  · exact draft_right_exponent n _ (by change 2*(_ : ℕ)≤m+2*j+(n-m-ℓ)+2; omega)
  · exact draft_right_exponent n _ (by change 2*(_ : ℕ)≤m+2*j+(n-m-ℓ)+2; omega)

/-- The packed histogram builder and the residue joins each generate the
four partial lists. Charge both traversals to the same side's stage. -/
def draftBaseCost (weights : List ℤ) (i : Fin 6) : ℝ :=
  let out := buildDraftSplit weights
  let s := out.1
  let j := layerRadius (prefixLength weights.length)
  ![0,0,(out.2:ℝ),
    2*((binaryRecords s.bucket.leftOuter).2+(binaryRecords s.bucket.leftInner).2:ℝ),
    2*((rightPartialRecords s.outerPrefix s.rightOuterOutside j).2+
      (rightPartialRecords s.innerPrefix s.rightInnerOutside j).2:ℝ),0] i

theorem draft_base_cost_contract (weights : List ℤ) (i : Fin 6) :
    draftBaseCost weights i≤(12*(weights.length:ℝ)+20)*draftStageVolume weights.length i := by
  let n := weights.length
  let s := (buildDraftSplit weights).1
  let j := layerRadius (prefixLength n)
  obtain ⟨_,hpref,_,hL,hR,hA,hB⟩ := build_draft_split_contract weights
  have hm : prefixLength n≤n := by unfold prefixLength; omega
  have hoa : s.outerPrefix.length≤n := by change s.outerPrefix.length+s.innerPrefix.length=_ at hpref; omega
  have hob : s.innerPrefix.length≤n := by change s.outerPrefix.length+s.innerPrefix.length=_ at hpref; omega
  have hleft (xs : List ℤ) :
      ((binaryRecords xs).2:ℝ)≤3*(2:ℝ)^xs.length := by
    have h := binary_records_visits xs
    exact_mod_cast (show (binaryRecords xs).2≤3*2^xs.length by omega)
  have hright (xs ys : List ℤ) (hx : xs.length≤n) :
      ((rightPartialRecords xs ys j).2:ℝ)≤(3*(n:ℝ)+5)*(2:ℝ)^(xs.length+j+ys.length) := by
    have hn : (3*(xs.length:ℝ)+5)≤3*(n:ℝ)+5 := by gcongr
    exact (by exact_mod_cast right_partial_records_visits xs ys j :
      ((rightPartialRecords xs ys j).2:ℝ)≤(3*(xs.length:ℝ)+5)*(2:ℝ)^(xs.length+j+ys.length)).trans
        (mul_le_mul_of_nonneg_right hn (by positivity))
  have hsetup : ((buildDraftSplit weights).2:ℝ)≤3*(n:ℝ)+20 := by
    exact_mod_cast (build_draft_split_spec weights).2.2.2.2.2.2.2
  have hunit : (1:ℝ)≤draftStageVolume n 2 := by
    change 1≤(2:ℝ)^((prefixLength n:ℝ)+log2 ((prefixLength n).choose j))
    have hK : (1:ℝ)≤(prefixLength n).choose j := by exact_mod_cast draft_choose_pos n
    exact Real.one_le_rpow (by norm_num) (add_nonneg (by positivity)
      (div_nonneg (Real.log_nonneg hK) (Real.log_nonneg (by norm_num))))
  fin_cases i
  · exact mul_nonneg (by positivity) (draft_stage_volume_nonneg _ _)
  · exact mul_nonneg (by positivity) (draft_stage_volume_nonneg _ _)
  · change ((buildDraftSplit weights).2:ℝ)≤_
    change _≤(12*(n:ℝ)+20)*draftStageVolume n 2
    calc
      _ ≤ 3*(n:ℝ)+20 := hsetup
      _ ≤ (12*(n:ℝ)+20)*1 := by linarith [show (0:ℝ)≤n by positivity]
      _ ≤ _ := mul_le_mul_of_nonneg_left hunit (by positivity)
  · change 2*(((binaryRecords s.bucket.leftOuter).2:ℝ)+(binaryRecords s.bucket.leftInner).2)≤_
    have hl := (hleft s.bucket.leftOuter).trans
      (mul_le_mul_of_nonneg_left hL (show (0:ℝ)≤3 by norm_num))
    have hr := (hleft s.bucket.leftInner).trans
      (mul_le_mul_of_nonneg_left hR (show (0:ℝ)≤3 by norm_num))
    exact (show _≤12*draftStageVolume n 3 by linarith).trans
      (mul_le_mul_of_nonneg_right (by linarith [show (0:ℝ)≤n by positivity])
        (draft_stage_volume_nonneg _ _))
  · change 2*(((rightPartialRecords s.outerPrefix s.rightOuterOutside j).2:ℝ)+
      (rightPartialRecords s.innerPrefix s.rightInnerOutside j).2)≤_
    change _≤(12*(n:ℝ)+20)*draftStageVolume n 4
    have ha := (hright _ _ hoa).trans (mul_le_mul_of_nonneg_left hA (by positivity))
    have hb := (hright _ _ hob).trans (mul_le_mul_of_nonneg_left hB (by positivity))
    calc
      _ ≤ 2*((3*(n:ℝ)+5)*draftStageVolume n 4+(3*(n:ℝ)+5)*draftStageVolume n 4) := by linarith
      _ = _ := by ring
  · exact mul_nonneg (by positivity) (draft_stage_volume_nonneg _ _)


/-- The automatic solver with a split computed from the original list. -/
def solveDraftExact (weights : List ℤ) (target : ℤ) : Option ExactWitness × ℕ :=
  solveAutoExact weights.length (buildDraftSplit weights).1 target

/-- The cost ledger of one run. Base work includes both generations of the
partial lists. Large arithmetic is charged separately by operand capacity. -/
def draftCountedWork (weights : List ℤ) (target : ℤ) (allowance : ℝ) : ℝ :=
  let n := weights.length
  let s := (buildDraftSplit weights).1
  let j := layerRadius (prefixLength n)
  let search := selectPassingPrime s.prefixWeights j
  let p := search.modulus
  letI : NeZero p := ⟨(prime_search_modulus_pos search).ne'⟩
  let constructed := greedyHammingCover (p := p) s.prefixWeights j
  let run := runPackedBuckets s.bucket j (finiteResidue target) constructed.residues
  let leftHist := run.histograms.1
  let rightHist := run.histograms.2
  (∑ i : Fin 6, draftBaseCost weights i)+(1+allowance)*(search.directionWork+search.windowWork)+
    (constructed.visits:ℝ)+allowance*constructed.operandBits+
    leftHist.rowVisits+rightHist.rowVisits+leftHist.digitWork+rightHist.digitWork+
    allowance*(leftHist.operandBits+rightHist.operandBits)+
    run.result.rotationVisits+run.result.left.2+run.result.right.2+(solveDraftExact weights target).2

/-- The remaining overhead depends on the input and arithmetic allowance,
independently of the target. -/
noncomputable def draftCountedOverhead (weights : List ℤ) (allowance : ℝ) : ℝ :=
  let n := weights.length
  let s := (buildDraftSplit weights).1
  let m := prefixLength n
  let j := layerRadius m
  let search := selectPassingPrime s.prefixWeights j
  let p := search.modulus
  letI : NeZero p := ⟨(prime_search_modulus_pos search).ne'⟩
  let factor := primeExpansion s.prefixWeights
  let cover := (greedyHammingCover (p := p) s.prefixWeights j).residues
  let c : ℝ := cover.length
  let dL : ℝ := residueBucketDepth p 0
  let dR : ℝ := residueBucketDepth p j
  let probes := max (dL+2+(dL+4)*c) (dR+2+(dR+4)*c)
  let hist := max 6 ((factor:ℝ)*bucketHistogramStageFactor p s.bucket j allowance)
  let exactWork := 2*c*(exactStageFactor n cover.length:ℝ)
  let coverWork := greedyCoverStageFactor m j p factor allowance
  let primeWork := primeStageOverhead s.prefixWeights j allowance
  (12*(n:ℝ)+20)+primeWork+coverWork+exactWork+hist+
    ((factor:ℝ)+1)*(c+1)+probes+4*c

/-- The runtime envelope derives the split and base work from the input.
It discharges the partial-list-volume and stage-cost contracts internally. -/
theorem draft_counted_runtime (weights : List ℤ) (target : ℤ)
    (hn : 17≤weights.length) (distinct : Distinct (buildDraftSplit weights).1.weights)
    (allowance : ℝ) (ha : 0≤allowance) :
    draftCountedWork weights target allowance≤
      6144*draftCountedOverhead weights allowance*((prefixLength weights.length:ℝ)+1)^2*
        (2:ℝ)^((432838/1000000:ℝ)*weights.length) := by
  let s := (buildDraftSplit weights).1
  let n := weights.length
  let j := layerRadius (prefixLength n)
  obtain ⟨hs,hp,hr,hlo,hli,hro,hri⟩ := build_draft_split_contract weights
  have ha₀ : ((binaryRecords s.bucket.leftOuter).1.length:ℝ)≤draftStageVolume n 3 := by
    rw [binary_records_length,Nat.cast_pow,Nat.cast_ofNat]
    exact hlo
  have ha₁ : ((binaryRecords s.bucket.leftInner).1.length:ℝ)≤draftStageVolume n 3 := by
    rw [binary_records_length,Nat.cast_pow,Nat.cast_ofNat]
    exact hli
  have hb₀ : ((rightPartialRecords s.outerPrefix s.rightOuterOutside j).1.length:ℝ)≤
      draftStageVolume n 4 :=
    (by exact_mod_cast right_partial_records_length s.outerPrefix s.rightOuterOutside j :
      ((rightPartialRecords s.outerPrefix s.rightOuterOutside j).1.length:ℝ)≤
        (2:ℝ)^(s.outerPrefix.length+j+s.rightOuterOutside.length)).trans hro
  have hb₁ : ((rightPartialRecords s.innerPrefix s.rightInnerOutside j).1.length:ℝ)≤
      draftStageVolume n 4 :=
    (by exact_mod_cast right_partial_records_length s.innerPrefix s.rightInnerOutside j :
      ((rightPartialRecords s.innerPrefix s.rightInnerOutside j).1.length:ℝ)≤
        (2:ℝ)^(s.innerPrefix.length+j+s.rightInnerOutside.length)).trans hri
  exact auto_exact_runtime_envelope n hn s target distinct (draftBaseCost weights)
    (12*(n:ℝ)+20) allowance (by positivity) ha (draft_base_cost_contract weights)
    hs hp hr ha₀ ha₁ hb₀ hb₁


/-- The input order corresponding to the four witness masks. -/
def ExactSplit.inputWeights (s : ExactSplit) : List ℤ :=
  s.bucket.leftOuter ++ (s.bucket.leftInner ++ (s.rightOuterOutside ++ s.rightInnerOutside))

/-- Concatenate the four partial masks back into the original input order. -/
def packExactWitness (s : ExactSplit) (w : ExactWitness) : ℕ :=
  w.outerLeft+2^s.bucket.leftOuter.length*
    (w.innerLeft+2^s.bucket.leftInner.length*
      (w.outerRight+2^s.rightOuterOutside.length*w.innerRight))

private theorem pack_exact_witness (s : ExactSplit) (w : ExactWitness)
    (h : ValidExactWitness s w) :
    packExactWitness s w<2^s.inputWeights.length ∧
      selectedWeight s.inputWeights (packExactWitness s w)=w.weight s := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  constructor
  · simp only [ExactSplit.inputWeights,List.length_append,packExactWitness]
    exact mask_concat_lt _ _ _ _ ha (mask_concat_lt _ _ _ _ hb
      (mask_concat_lt _ _ _ _ hc hd))
  · simp only [ExactSplit.inputWeights,ExactWitness.weight,packExactWitness,
      mask_concat_weight _ _ _ _ ha,mask_concat_weight _ _ _ _ hb,
      mask_concat_weight _ _ _ _ hc]
    ring

private theorem pack_exact_witness_inj (s : ExactSplit) (a b : ExactWitness)
    (ha : ValidExactWitness s a) (hb : ValidExactWitness s b)
    (he : packExactWitness s a=packExactWitness s b) : a=b := by
  obtain ⟨ha₀,ha₁,ha₂,_⟩ := ha
  obtain ⟨hb₀,hb₁,hb₂,_⟩ := hb
  have split (k lo hi lo' hi' : ℕ) (hl : lo<2^k) (hl' : lo'<2^k)
      (heq : lo+2^k*hi=lo'+2^k*hi') : lo=lo' ∧ hi=hi' := by
    have hh := congrArg (· / 2^k) heq
    dsimp only at hh
    rw [mask_concat_div _ _ _ hl,mask_concat_div _ _ _ hl'] at hh
    exact ⟨by rw [hh] at heq; exact Nat.add_right_cancel heq,hh⟩
  obtain ⟨h₀,hrest⟩ := split _ _ _ _ _ ha₀ hb₀ he
  obtain ⟨h₁,hrest⟩ := split _ _ _ _ _ ha₁ hb₁ hrest
  obtain ⟨h₂,h₃⟩ := split _ _ _ _ _ ha₂ hb₂ hrest
  cases a
  cases b
  simp_all

private theorem pack_exact_witness_surj (s : ExactSplit) (k : ℕ)
    (hk : k<2^s.inputWeights.length) :
    ∃ w, ValidExactWitness s w ∧ packExactWitness s w=k := by
  let a : ℕ := 2^s.bucket.leftOuter.length
  let b : ℕ := 2^s.bucket.leftInner.length
  let c : ℕ := 2^s.rightOuterOutside.length
  let d : ℕ := 2^s.rightInnerOutside.length
  rw [ExactSplit.inputWeights,List.length_append,List.length_append,List.length_append,
    pow_add,pow_add,pow_add] at hk
  change k<a*(b*(c*d)) at hk
  have ha : 0<a := by dsimp [a]; positivity
  have hb : 0<b := by dsimp [b]; positivity
  have hc : 0<c := by dsimp [c]; positivity
  have htail : k/a < b*(c*d) := (Nat.div_lt_iff_lt_mul ha).mpr (by rwa [Nat.mul_comm])
  have htail' : (k/a)/b < c*d := (Nat.div_lt_iff_lt_mul hb).mpr (by rwa [Nat.mul_comm])
  have htail'' : ((k/a)/b)/c < d := (Nat.div_lt_iff_lt_mul hc).mpr (by rwa [Nat.mul_comm])
  refine ⟨⟨k%a,(k/a)%b,((k/a)/b)%c,((k/a)/b)/c⟩,
    ⟨Nat.mod_lt _ ha,Nat.mod_lt _ hb,Nat.mod_lt _ hc,htail''⟩,?_⟩
  change k%a+a*((k/a)%b+b*(((k/a)/b)%c+c*(((k/a)/b)/c)))=k
  rw [Nat.mod_add_div,Nat.mod_add_div,Nat.mod_add_div]

private theorem distinct_exact_split_of_input (s : ExactSplit)
    (hd : Distinct (listWeights s.inputWeights)) : Distinct s.weights := by
  intro f g he
  let fromFunction (v : (Sum (Sum (Fin s.bucket.leftOuter.length) (Fin s.bucket.leftInner.length))
      (Sum (Fin s.rightOuterOutside.length) (Fin s.rightInnerOutside.length))) → Bool) : ExactWitness :=
    ⟨functionMask _ (fun i => v (.inl (.inl i))),
      functionMask _ (fun i => v (.inl (.inr i))),
      functionMask _ (fun i => v (.inr (.inl i))),
      functionMask _ (fun i => v (.inr (.inr i)))⟩
  have hval (v : _ → Bool) : ValidExactWitness s (fromFunction v) :=
    ⟨function_mask_bounds _ _,function_mask_bounds _ _,
      function_mask_bounds _ _,function_mask_bounds _ _⟩
  have hf (v : _ → Bool) : witnessFunction s (fromFunction v)=v := by
    funext i
    rcases i with (i|i)|(i|i) <;>
      simp only [witnessFunction,fromFunction,Sum.elim_inl,Sum.elim_inr,mask_function_encode]
  let a := fromFunction f
  let b := fromFunction g
  obtain ⟨ha,haWeight⟩ := pack_exact_witness s a (hval f)
  obtain ⟨hb,hbWeight⟩ := pack_exact_witness s b (hval g)
  have hw : a.weight s=b.weight s := by
    calc
      a.weight s = weight s.weights f := by rw [← witness_function_weight,show witnessFunction s a=f from hf f]
      _ = weight s.weights g := he
      _ = b.weight s := by rw [← witness_function_weight,show witnessFunction s b=g from hf g]
  have he' : maskFunction s.inputWeights.length (packExactWitness s a)=
      maskFunction s.inputWeights.length (packExactWitness s b) := by
    apply hd
    unfold listWeights
    rw [weight_mask_function,weight_mask_function,haWeight,hbWeight,hw]
  have hab := pack_exact_witness_inj s a b (hval f) (hval g) (by
    simpa only [function_mask_decode _ _ ha,function_mask_decode _ _ hb] using
      congrArg (functionMask s.inputWeights.length) he')
  rw [← hf f,← hf g,show fromFunction f=fromFunction g from hab]

private theorem build_draft_split_input (weights : List ℤ) :
    (buildDraftSplit weights).1.inputWeights=weights :=
  (build_draft_split_spec weights).1

private def findDraftRow (target : ℤ) : List (ℤ × ℕ) → Option (ℤ × ℕ) × ℕ
  | [] => (none,0)
  | row::rest =>
    if row.1==target then (some row,1)
    else
      let result := findDraftRow target rest
      (result.1,result.2+1)

private theorem find_draft_row_spec (target : ℤ) (rows : List (ℤ × ℕ)) :
    (findDraftRow target rows).1=rows.find? (fun r => r.1==target) ∧
    (findDraftRow target rows).2≤rows.length := by
  induction rows with
  | nil => simp [findDraftRow]
  | cons row rest ih =>
    by_cases h : (row.1==target)=true
    · simp [findDraftRow,h]
    · simp [findDraftRow,h,ih.1,ih.2]

/-- Return the positional binary mask, with bit zero representing the first
input item. Bounded-size inputs use direct enumeration. -/
def solveDraft (weights : List ℤ) (target : ℤ) : Option ℕ :=
  if 17≤weights.length then
    (solveDraftExact weights target).1.map (packExactWitness (buildDraftSplit weights).1)
  else
    (findDraftRow target (binaryRecords weights).1).1.map Prod.snd

/-- Correctness on the original ordered input, including the small-input branch. -/
theorem solve_draft_spec (weights : List ℤ) (target : ℤ)
    (distinct : Distinct (fun i : Fin weights.length => weights[i])) :
    let ans := solveDraft weights target
    (∀ k, ans=some k → k<2^weights.length ∧ selectedWeight weights k=target) ∧
    (ans=none ↔ ¬∃ k<2^weights.length, selectedWeight weights k=target) := by
  dsimp only
  by_cases hn : 17≤weights.length
  · let s := (buildDraftSplit weights).1
    have hs : s.inputWeights=weights := build_draft_split_input weights
    have hD : Distinct s.weights := distinct_exact_split_of_input s
      (by rw [hs]; exact distinct)
    have hp : s.prefixWeights.length=prefixLength weights.length := by
      simpa [ExactSplit.prefixWeights] using (build_draft_split_contract weights).2.1
    obtain ⟨hf,hno⟩ := solve_auto_exact_spec weights.length hn s target hp hD
    simp only [solveDraft,if_pos hn]
    change (∀ k, ((solveDraftExact weights target).1.map (packExactWitness s))=some k →
      k<2^weights.length ∧ selectedWeight weights k=target) ∧
      (((solveDraftExact weights target).1.map (packExactWitness s))=none ↔
        ¬∃ k<2^weights.length, selectedWeight weights k=target)
    constructor
    · intro k he
      obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp he
      obtain ⟨hv,ht⟩ := hf _ hw
      obtain ⟨hr,he⟩ := pack_exact_witness s w hv
      simpa [hs,ht] using And.intro hr he
    · rw [Option.map_eq_none_iff,show (solveDraftExact weights target).1=none ↔ _ from hno]
      rw [← hs]
      constructor
      · rintro he ⟨k,hk,ht⟩
        obtain ⟨w,hw,rfl⟩ := pack_exact_witness_surj s k hk
        exact he ⟨w,hw,(pack_exact_witness s w hw).2.symm.trans ht⟩
      · rintro he ⟨w,hw,ht⟩
        exact he ⟨packExactWitness s w,(pack_exact_witness s w hw).1,
          (pack_exact_witness s w hw).2.trans ht⟩
  · simp only [solveDraft,if_neg hn,(find_draft_row_spec _ _).1]
    constructor
    · intro k he
      obtain ⟨⟨key,mask⟩,hfind,rfl⟩ := Option.map_eq_some_iff.mp he
      have hrow := List.mem_of_find?_eq_some hfind
      have hkey := List.find?_some hfind
      simpa using (binary_records_correct weights key mask).mp hrow |>.imp id (fun h =>
        h.symm.trans (beq_iff_eq.mp hkey))
    · rw [Option.map_eq_none_iff,List.find?_eq_none]
      constructor
      · rintro h ⟨k,hk,ht⟩
        have hm := (binary_records_correct weights target k).mpr ⟨hk,ht.symm⟩
        exact h _ hm (by simp)
      · intro h a ha ht
        obtain ⟨hr,he⟩ := (binary_records_correct weights a.1 a.2).mp ha
        exact h ⟨a.2,hr,he.symm.trans (beq_iff_eq.mp ht)⟩


/-- A common polynomial bound on the widths, tree depths, and cover size
used in the counted runtime. The magnitude parameter is a bit length. -/
def draftDimensionBudget (n bits : ℕ) : ℕ :=
  let t := n+2*(4096+8*(n+1)*bits)+3
  let rounds := (3*t+1)*(2*t+1)
  3*t+rounds+10

private theorem draft_pow_clog_le {value width : ℕ} (h : value≤2^width) :
    Nat.clog 2 value≤width := Nat.clog_le_of_le_pow h

private theorem draft_depth_modulus (p cap t : ℕ) (hp : p≤2^t) :
    histogramDepth p cap≤cap+2+t := by
  apply draft_pow_clog_le
  have hc : cap+1≤2^(cap+1) := (Nat.lt_two_pow_self).le
  calc
    (cap+1)*(2*p) ≤ (2:ℕ)^(cap+1)*(2*p) := Nat.mul_le_mul_right _ hc
    _ ≤ (2:ℕ)^(cap+1)*(2*2^t) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hp)
    _ = _ := by rw [pow_add, show cap+2=cap+1+1 from rfl,pow_add,pow_one]; ring

/-- A polynomial uniform majorant of all histogram coefficients. -/
private def draftHistogramPolynomial (d allowance : ℝ) : ℝ :=
  4*(d+1)*(2+4*d*(d+2)+allowance*d)+(2*(d+2)+d+2)

private theorem draft_histogram_polynomial_nonneg (d allowance : ℝ) (hd : 0≤d)
    (ha : 0≤allowance) : 0≤draftHistogramPolynomial d allowance := by
  unfold draftHistogramPolynomial
  positivity

private theorem draft_histogram_poly_le (p cap width budget : ℕ) (allowance : ℝ)
    (ha : 0≤allowance) (hc : cap≤budget) (hw : width≤budget)
    (hd : histogramDepth p cap≤budget) :
    packedHistogramFactor p cap width allowance≤draftHistogramPolynomial budget allowance := by
  unfold packedHistogramFactor draftHistogramPolynomial
  dsimp only
  gcongr

private def draftDirectionPolynomial (d : ℝ) : ℝ :=
  d*(4*d+7+(3*(2*d+1)+2)*d)+d+d+2

private def draftWindowPolynomial (d : ℝ) : ℝ :=
  4*d+8+3*d+d*((7*(d+2)+3)+(2*d+4)*(d+2))*(2*d+3)

private theorem draft_direction_poly_nonneg (d : ℝ) (hd : 0≤d) :
    0≤draftDirectionPolynomial d := by
  unfold draftDirectionPolynomial
  positivity

private theorem draft_window_poly_nonneg (d : ℝ) (hd : 0≤d) :
    0≤draftWindowPolynomial d := by
  unfold draftWindowPolynomial
  positivity

private theorem draft_direction_poly_le (m bits j D : ℕ)
    (hm : m≤D) (hb : bits≤D) (hj : j≤D) :
    (primeDirectionFactor m bits j:ℝ)≤draftDirectionPolynomial D := by
  unfold primeDirectionFactor directionLevelFactor draftDirectionPolynomial
  push_cast
  gcongr

private theorem draft_window_poly_le (a K j D : ℕ)
    (ha : a≤D) (hj : j≤D) (hk : exactDepth (K+1)≤D) :
    (normalizedWindowFactor a K j:ℝ)≤draftWindowPolynomial D := by
  unfold normalizedWindowFactor draftWindowPolynomial
  dsimp only
  push_cast
  gcongr

private theorem draft_probe_poly_le (x c D : ℕ) (hx : x≤D) (hc : c≤D) :
    (x:ℝ)+2+((x:ℝ)+4)*c≤(D:ℝ)+2+((D:ℝ)+4)*D := by
  gcongr

private theorem draft_cover_poly_le (m F f D : ℕ) (coverHist H : ℝ)
    (hm : m≤D) (hF : F≤D) (hf : f≤D)
    (hh : coverHist≤H) (hh₀ : 0≤coverHist) :
    5*(m:ℝ)+9+3*(F:ℝ)+2*((f:ℝ)+1)*F*(coverHist+24)≤
      5*(D:ℝ)+9+3*(D:ℝ)+2*((D:ℝ)+1)*D*(H+24) := by
  gcongr

private theorem draft_exact_poly_le (n c D : ℕ) (hn : n≤D) (hc : c≤D)
    (hd : exactDepth c≤D) :
    2*(c:ℝ)*(exactStageFactor n c:ℝ)≤2*(D:ℝ)*(3*((D:ℝ)+D)+D+4) := by
  unfold exactStageFactor
  push_cast
  gcongr

/-- A polynomial in the input size parameters and arithmetic allowance. -/
noncomputable def draftOverheadPolynomial (n bits : ℕ) (allowance : ℝ) : ℝ :=
  let d : ℝ := draftDimensionBudget n bits
  let hist := draftHistogramPolynomial d allowance
  let direction := draftDirectionPolynomial d
  let window := draftWindowPolynomial d
  12*d+20+(1+allowance)*(direction+(d+1)*window)+
    (5*d+9+3*d+2*(d+1)*d*(hist+24))+
    2*d*(3*(d+d)+d+4)+(6+d*(hist+hist))+
    (d+1)*(d+1)+(d+2+(d+4)*d)+4*d

private theorem draft_overhead_polynomial_nonneg (n bits : ℕ)
    (allowance : ℝ) (ha : 0≤allowance) : 0≤draftOverheadPolynomial n bits allowance := by
  unfold draftOverheadPolynomial
  generalize draftDimensionBudget n bits = d
  have hh := draft_histogram_polynomial_nonneg (d:ℝ) allowance (by positivity) ha
  unfold draftDirectionPolynomial draftWindowPolynomial
  dsimp only
  positivity

set_option maxHeartbeats 600000 in
/-- Close the remaining size-dependent coefficients in the stage envelope
by an explicit polynomial. -/
theorem draft_overhead_polynomial (weights : List ℤ) (hn : 17≤weights.length)
    (distinct : Distinct (buildDraftSplit weights).1.weights)
    (allowance : ℝ) (ha : 0≤allowance) :
    draftCountedOverhead weights allowance≤
      draftOverheadPolynomial weights.length (primeMagnitudeBits weights) allowance := by
  let n := weights.length
  let s := (buildDraftSplit weights).1
  let m := prefixLength n
  let j := layerRadius m
  let K := m.choose j
  let F := primeExpansion s.prefixWeights
  let a := primeWindowDepth s.prefixWeights j
  let p := (selectPassingPrime s.prefixWeights j).modulus
  letI : NeZero p := ⟨(prime_search_modulus_pos _).ne'⟩
  let c := (greedyHammingCover (p := p) s.prefixWeights j).residues.length
  let f := greedyCoverRounds m j p
  let b := primeMagnitudeBits weights
  let t := n+2*(4096+8*(n+1)*b)+3
  let u := (3*t+1)*(2*t+1)
  let D := draftDimensionBudget n b
  have ht : D=3*t+u+10 := rfl
  obtain ⟨hl,hpref,hr,_,_,_,_⟩ := build_draft_split_contract weights
  change s.bucket.leftOuter.length+s.bucket.leftInner.length=m+outsideLeft n m j at hl
  change s.outerPrefix.length+s.innerPrefix.length=m at hpref
  change m+outsideLeft n m j+(s.rightOuterOutside.length+s.rightInnerOutside.length)=n at hr
  have hm : s.prefixWeights.length=m := by simpa [ExactSplit.prefixWeights] using hpref
  obtain ⟨h2m,h2j,_⟩ := draft_split_parameters n
  change 2*m≤n at h2m
  change 2*j≤m at h2j
  have hj : 2*j≤s.prefixWeights.length := by omega
  have hmₙ : m≤n := by omega
  have hs : s.inputWeights=weights := build_draft_split_input weights
  have hmass : prefixAbsMass s.prefixWeights≤prefixAbsMass weights := by
    rw [← hs]
    simp only [ExactSplit.inputWeights,ExactSplit.bucket,ExactSplit.prefixWeights,
      prefixAbsMass,List.map_append,List.sum_append]
    omega
  have hb : primeMagnitudeBits s.prefixWeights≤b :=
    natural_bits_le (natural_bits_pos _) (hmass.trans_lt (natural_fits_bits _))
  have hF : F≤2*(4096+8*(n+1)*b) := by
    unfold F primeExpansion
    rw [hm]
    gcongr
  have hpow : F*K≤2^t := by
    calc
      F*K ≤ (2:ℕ)^F*2^m := Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.choose_le_two_pow _ _)
      _ = 2^(F+m) := (pow_add _ _ _).symm
      _ ≤ 2^t := Nat.pow_le_pow_right (by decide) (by dsimp [t]; omega)
  have hK : 2≤K := draft_choose_ge_two n hn
  have haPow : (2:ℕ)^a≤F*K := by
    have h := (prime_window_depth_contract s.prefixWeights j
      (by rw [hm]; change 0<K; omega)).2.2
    simpa only [a,F,hm] using h
  have haT : a≤t := by
    by_contra! h
    exact (not_lt_of_ge (haPow.trans hpow)) (Nat.pow_lt_pow_right (by decide) h)
  obtain ⟨_,_,hpF,_⟩ := selected_modulus_certificate s.prefixWeights j hj
    (distinct_prefix_of_distinct s distinct)
  change p≤F*s.prefixWeights.length.choose j at hpF
  rw [hm] at hpF
  have hp : p≤2^t := hpF.trans hpow
  have hplog := draft_pow_clog_le hp
  have hTn : n≤t := by dsimp [t]; omega
  have hTF : F≤t := by dsimp [t]; omega
  have htb : b≤t := by
    dsimp [t]
    have h : b≤(n+1)*b := by
      simpa using Nat.mul_le_mul_right b (show 1≤n+1 by omega)
    have h' := Nat.mul_le_mul_left 8 h
    rw [← Nat.mul_assoc] at h'
    omega
  have hfuel : f≤u := by
    refine (greedy_cover_rounds_le m j p F hK hpF).trans ?_
    unfold u
    gcongr
    omega
  have hc : c≤f := by
    unfold c greedyHammingCover
    have h := greedy_cover_loop_length (greedyCoverRounds s.prefixWeights.length j p)
      ((initialCoverRows p s.prefixWeights j).map Prod.fst)
    change _≤f
    simpa only [← hm, f] using h
  have hdk : exactDepth (K+1)≤m+2 := by
    apply exact_depth_le_of_length
    have h := Nat.choose_le_two_pow m j
    have hh : 1≤(2:ℕ)^m := Nat.one_le_pow _ _ (by decide)
    rw [pow_add]
    norm_num
    omega
  have hdc : exactDepth c≤c+1 := draft_pow_clog_le (show c+1<2^(c+1) from Nat.lt_two_pow_self).le
  have hD : n≤D ∧ m≤D ∧ j≤D ∧ F≤D ∧ a≤D ∧
      primeMagnitudeBits s.prefixWeights≤D ∧ f≤D ∧ c≤D ∧
      exactDepth (K+1)≤D ∧ exactDepth c≤D := by
    refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,
      by omega,by omega,by omega,by omega⟩
  obtain ⟨hnD,hmD,hjD,hFD,haD,hbD,hfD,hcD,hdkD,hdcD⟩ := hD
  have hDH (cap : ℕ) (h : cap≤j) : histogramDepth p cap≤D :=
    (draft_depth_modulus p cap t hp).trans (by omega)
  have hDB (cap : ℕ) (h : cap≤j) : residueBucketDepth p cap≤D := by
    refine le_trans ?_ (hDH cap h)
    apply Nat.clog_mono_right
    exact Nat.mul_le_mul_left _ (by omega)
  have hwidth := bucket_histogram_widths s.bucket j
  have hwl : leftHistogramWidth s.bucket≤D := hwidth.1.trans (by omega)
  have hwr : rightHistogramWidth s.bucket j≤D := hwidth.2.trans (by
    change s.outerPrefix.length+s.innerPrefix.length+
      s.rightOuterOutside.length+s.rightInnerOutside.length+2*j+3≤D
    omega)
  have hcw : histogramWidth p p≤D := (greedy_cover_dense_dimensions p).2.trans (by omega)
  let H := draftHistogramPolynomial D allowance
  have hD₀ : (0:ℝ)≤D := Nat.cast_nonneg _
  have hH : 0≤H := draft_histogram_polynomial_nonneg _ _ hD₀ ha
  have hhist : bucketHistogramStageFactor p s.bucket j allowance≤H+H :=
    add_le_add (draft_histogram_poly_le _ _ _ _ allowance ha (by omega) hwl (hDH 0 (by omega)))
      (draft_histogram_poly_le _ _ _ _ allowance ha hjD hwr (hDH j le_rfl))
  have hcovhist : coverHistogramFactor p allowance≤H :=
    draft_histogram_poly_le _ _ _ _ allowance ha (by omega) hcw (hDH 0 (by omega))
  let d : ℝ := D
  let direction := draftDirectionPolynomial d
  let window := draftWindowPolynomial d
  have hw : 0≤window := draft_window_poly_nonneg _ hD₀
  have hdir : 0≤direction := draft_direction_poly_nonneg _ hD₀
  have hprime : primeStageOverhead s.prefixWeights j allowance≤
      (1+allowance)*(direction+(d+1)*window) := by
    unfold primeStageOverhead
    rw [hm]
    apply mul_le_mul_of_nonneg_left _ (by linarith only [ha])
    apply max_le
    · exact (draft_direction_poly_le _ _ _ _ hmD hbD hjD).trans
        (le_add_of_nonneg_right (mul_nonneg (add_nonneg hD₀ (by norm_num)) hw))
    · push_cast
      change ((F:ℝ)+1)*(normalizedWindowFactor a K j:ℝ)≤direction+(d+1)*window
      have hF' : (F:ℝ)≤d := by change (F:ℝ)≤(D:ℝ); exact_mod_cast hFD
      have hw' : ((F:ℝ)+1)*(normalizedWindowFactor a K j:ℝ)≤(d+1)*window :=
        mul_le_mul (add_le_add hF' (le_refl (1:ℝ)))
          (draft_window_poly_le _ _ _ _ haD hjD hdkD) (Nat.cast_nonneg _) (add_nonneg hD₀ (by norm_num))
      exact hw'.trans (le_add_of_nonneg_left hdir)
  have hcover : greedyCoverStageFactor m j p F allowance≤
      5*d+9+3*d+2*(d+1)*d*(H+24) :=
    draft_cover_poly_le m F f D _ _ hmD hFD hfD hcovhist
      (histogram_factor_nonneg _ _ _ _ ha)
  have hexact := draft_exact_poly_le n c D hnD hcD hdcD
  have hF' : (F:ℝ)≤d := by change (F:ℝ)≤(D:ℝ); exact_mod_cast hFD
  have hC' : (c:ℝ)≤d := by change (c:ℝ)≤(D:ℝ); exact_mod_cast hcD
  have hN' : (n:ℝ)≤d := by change (n:ℝ)≤(D:ℝ); exact_mod_cast hnD
  have hhist' : max 6 ((F:ℝ)*bucketHistogramStageFactor p s.bucket j allowance)≤6+d*(H+H) := by
    apply max_le
    · exact le_add_of_nonneg_right (mul_nonneg hD₀ (add_nonneg hH hH))
    · calc
        _ ≤ (F:ℝ)*(H+H) := mul_le_mul_of_nonneg_left hhist (Nat.cast_nonneg _)
        _ ≤ d*(H+H) := mul_le_mul_of_nonneg_right hF' (add_nonneg hH hH)
        _ ≤ _ := le_add_of_nonneg_left (by norm_num)
  have hshape : ((F:ℝ)+1)*((c:ℝ)+1)≤(d+1)*(d+1) :=
    mul_le_mul (add_le_add hF' (le_refl (1:ℝ))) (add_le_add hC' (le_refl (1:ℝ)))
      (add_nonneg (Nat.cast_nonneg _) (by norm_num)) (add_nonneg hD₀ (by norm_num))
  have hlo : 12*(n:ℝ)+20≤12*d+20 := by linarith only [hN']
  have hcl : 4*(c:ℝ)≤4*d := by linarith only [hC']
  have hscan := max_le
    (draft_probe_poly_le _ c D (hDB 0 (by omega)) hcD)
    (draft_probe_poly_le _ c D (hDB j le_rfl) hcD)
  change 12*(n:ℝ)+20+primeStageOverhead s.prefixWeights j allowance+
    greedyCoverStageFactor m j p F allowance+2*(c:ℝ)*(exactStageFactor n c:ℝ)+
    max 6 ((F:ℝ)*bucketHistogramStageFactor p s.bucket j allowance)+
    ((F:ℝ)+1)*((c:ℝ)+1)+max
      ((residueBucketDepth p 0:ℝ)+2+((residueBucketDepth p 0:ℝ)+4)*c)
      ((residueBucketDepth p j:ℝ)+2+((residueBucketDepth p j:ℝ)+4)*c)+4*c ≤ _
  change _≤12*d+20+(1+allowance)*(direction+(d+1)*window)+
    (5*d+9+3*d+2*(d+1)*d*(H+24))+2*d*(3*(d+d)+d+4)+
    (6+d*(H+H))+(d+1)*(d+1)+(d+2+(d+4)*d)+4*d
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (add_le_add (add_le_add hlo hprime) hcover) hexact) hhist') hshape) hscan) hcl

/-- Fully explicit exponential envelope for the main branch's cost ledger.
The polynomial coefficient uses only the input size and arithmetic allowance. -/
theorem draft_counted_exponential (weights : List ℤ) (target : ℤ)
    (hn : 17≤weights.length) (distinct : Distinct (fun i : Fin weights.length => weights[i]))
    (allowance : ℝ) (ha : 0≤allowance) :
    draftCountedWork weights target allowance≤
      6144*draftOverheadPolynomial weights.length (primeMagnitudeBits weights) allowance*
        ((prefixLength weights.length:ℝ)+1)^2*(2:ℝ)^((432838/1000000:ℝ)*weights.length) := by
  have hd : Distinct (buildDraftSplit weights).1.weights :=
    distinct_exact_split_of_input _ (by rw [build_draft_split_input]; exact distinct)
  refine (draft_counted_runtime weights target hn hd allowance ha).trans ?_
  have h := draft_overhead_polynomial weights hn hd allowance ha
  gcongr

/-- If each input magnitude fits in 'width' bits, the magnitude parameter in
the polynomial fits within 'n + width'. -/
theorem draft_input_magnitude_bits (weights : List ℤ) (width : ℕ) (hw : 0<width)
    (h : ∀ w∈weights, w.natAbs<2^width) :
    primeMagnitudeBits weights≤weights.length+width := by
  have hsum : prefixAbsMass weights≤weights.length*2^width :=
    map_sum_le_const _ _ _ fun w hw' => (h w hw').le
  apply natural_bits_le (by omega)
  rw [pow_add]
  exact hsum.trans_lt (Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity))


/-- The top-level ledger charges the bounded enumeration directly. The main
branch also charges the top-level input scan and mask assembly. -/
def solveDraftWork (weights : List ℤ) (target : ℤ) (allowance : ℝ) : ℝ :=
  if 17≤weights.length then
    draftCountedWork weights target allowance+12*(weights.length:ℝ)+20
  else
    let rows := binaryRecords weights
    (rows.2:ℝ)+(findDraftRow target rows.1).2+weights.length+5

theorem solve_draft_small_work (weights : List ℤ) (target : ℤ) (allowance : ℝ)
    (hn : weights.length<17) :
    solveDraftWork weights target allowance≤262165 := by
  have hscan := (find_draft_row_spec target (binaryRecords weights).1).2
  rw [binary_records_length] at hscan
  have hgen := binary_records_visits weights
  have hpow : (2:ℕ)^weights.length≤65536 :=
    (Nat.pow_le_pow_right (by decide) (show weights.length≤16 by omega)).trans (by decide)
  simp only [solveDraftWork,if_neg (not_le_of_gt hn)]
  have h : (binaryRecords weights).2+(findDraftRow target (binaryRecords weights).1).2+
      weights.length+5≤262165 := by omega
  exact_mod_cast h

/-- The uniform counted bound, including both branches of the raw-input solver. -/
theorem solve_draft_counted_exponential (weights : List ℤ) (target : ℤ)
    (distinct : Distinct (fun i : Fin weights.length => weights[i]))
    (allowance : ℝ) (ha : 0≤allowance) :
    solveDraftWork weights target allowance ≤
      (6144*draftOverheadPolynomial weights.length (primeMagnitudeBits weights) allowance*
        ((weights.length:ℝ)+1)^2+12*(weights.length:ℝ)+262185)*
        (2:ℝ)^((432838/1000000:ℝ)*weights.length) := by
  let n := weights.length
  let E := (2:ℝ)^((432838/1000000:ℝ)*n)
  let C := 6144*draftOverheadPolynomial n (primeMagnitudeBits weights) allowance*
    ((n:ℝ)+1)^2
  have hE : 1≤E := Real.one_le_rpow (by norm_num) (by positivity)
  have hpoly := draft_overhead_polynomial_nonneg n (primeMagnitudeBits weights) allowance ha
  have hC : 0≤C := by dsimp only [C]; positivity
  change _≤(C+12*(n:ℝ)+262185)*E
  by_cases hn : 17≤weights.length
  · simp only [solveDraftWork,if_pos hn]
    let C₀ := 6144*draftOverheadPolynomial n (primeMagnitudeBits weights) allowance*
      ((prefixLength n:ℝ)+1)^2
    have hfit : prefixLength n≤n := by unfold prefixLength; omega
    have hC₀ : C₀≤C := by
      dsimp only [C₀,C]
      gcongr
    have h : draftCountedWork weights target allowance≤C*E :=
      (draft_counted_exponential weights target hn distinct allowance ha).trans
        (mul_le_mul_of_nonneg_right hC₀ (by positivity))
    have hRest : 12*(n:ℝ)+20≤(12*(n:ℝ)+262185)*E := calc
      _ ≤ (12*(n:ℝ)+262185)*1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hE (by positivity)
    rw [show C+12*(n:ℝ)+262185=C+(12*(n:ℝ)+262185) by ring,add_mul]
    linarith only [h,hRest]
  · refine (solve_draft_small_work weights target allowance (Nat.lt_of_not_ge hn)).trans ?_
    calc
      _ ≤ (C+12*(n:ℝ)+262185)*1 := by linarith [show (0:ℝ)≤n by positivity]
      _ ≤ _ := mul_le_mul_of_nonneg_left hE (by positivity)



/-! Bit-cost RAM semantics and a separate account of machine-lowering obligations. -/

namespace BitRAM

/-- A fixed-width word is either a value or a memory address. The RAM has a
constant-size register file and random access to its addressed word cells. -/
abbrev Word (width : ℕ) := Fin (2^width)
abbrev Register := Fin 16

structure State (width : ℕ) where
  pc : ℕ
  registers : Register → Word width
  memory : Word width → Word width

inductive Instruction (width : ℕ)
  | const (dst : Register) (value : Word width)
  | load (dst addr : Register)
  | store (addr src : Register)
  | add (dst lhs rhs : Register)
  | sub (dst lhs rhs : Register)
  | mul (dst lhs rhs : Register)
  | quotient (dst lhs rhs : Register)
  | modulo (dst lhs rhs : Register)
  | bitAnd (dst lhs rhs : Register)
  | equal (dst lhs rhs : Register)
  | less (dst lhs rhs : Register)
  | branchZero (src : Register) (onZero onNonzero : ℕ)
  | halt
  deriving Inhabited

private def toWord (width value : ℕ) : Word width :=
  ⟨value%2^width,Nat.mod_lt _ (by positivity)⟩

private def writeReg {width : ℕ} (s : State width) (dst : Register)
    (value : Word width) : State width :=
  { s with pc := s.pc+1, registers := fun r => if r=dst then value else s.registers r }

/-- One instruction in the word-level RAM. An unavailable instruction or halt
ends the run. Arithmetic on words is modular. -/
def step {width : ℕ} (program : Array (Instruction width)) (s : State width) :
    Option (State width) :=
  match program[s.pc]? with
  | none | some .halt => none
  | some (.const dst value) => some (writeReg s dst value)
  | some (.load dst addr) => some (writeReg s dst (s.memory (s.registers addr)))
  | some (.store addr src) =>
    some { s with pc := s.pc+1, memory := fun address =>
      if address=s.registers addr then s.registers src else s.memory address }
  | some (.add dst lhs rhs) =>
    some (writeReg s dst (toWord width ((s.registers lhs).val+(s.registers rhs).val)))
  | some (.sub dst lhs rhs) =>
    some (writeReg s dst (toWord width ((s.registers lhs).val+2^width-(s.registers rhs).val)))
  | some (.mul dst lhs rhs) =>
    some (writeReg s dst (toWord width ((s.registers lhs).val*(s.registers rhs).val)))
  | some (.quotient dst lhs rhs) =>
    some (writeReg s dst (toWord width ((s.registers lhs).val/(s.registers rhs).val)))
  | some (.modulo dst lhs rhs) =>
    some (writeReg s dst (toWord width ((s.registers lhs).val%(s.registers rhs).val)))
  | some (.bitAnd dst lhs rhs) =>
    some (writeReg s dst (toWord width ((s.registers lhs).val &&& (s.registers rhs).val)))
  | some (.equal dst lhs rhs) =>
    some (writeReg s dst (toWord width (decide (s.registers lhs=s.registers rhs)).toNat))
  | some (.less dst lhs rhs) =>
    some (writeReg s dst (toWord width (decide ((s.registers lhs).val<(s.registers rhs).val)).toNat))
  | some (.branchZero src yes no) =>
    some {s with pc := if (s.registers src).val=0 then yes else no}

/-- A schedule records ordinary word operations, linear-width operations and
the two fast-arithmetic requests. Runs charge the maximum of the two integer
operand widths. A primitive can use a constant number of arrays of that size. -/
inductive Trace
  | empty
  | words (count : ℕ)
  | linear (bits : ℕ)
  | multiply (bits : ℕ)
  | divrem (bits : ℕ)
  | seq (first second : Trace)

infixr:60 " thenᵣ " => Trace.seq

/-- The tariffs for multiword multiplication and quotient/remainder.
Word instructions cost 'wordCost' per operation, and a linear request costs
one unit per charged bit. -/
structure Tariff where
  wordCost : ℕ
  mulCost : ℕ → ℕ
  divCost : ℕ → ℕ

def Trace.cost (r : Tariff) : Trace → ℕ
  | .empty => 0
  | .words n => r.wordCost*n
  | .linear b => b
  | .multiply b => r.mulCost b
  | .divrem b => r.divCost b
  | .seq a b => a.cost r+b.cost r

def Trace.regular : Trace → ℕ
  | .empty | .multiply _ | .divrem _ => 0
  | .words n | .linear n => n
  | .seq a b => a.regular+b.regular

def Trace.capacity : Trace → ℕ
  | .empty | .words _ | .linear _ => 0
  | .multiply n | .divrem n => n
  | .seq a b => a.capacity+b.capacity

/-- The allowance only needs to hold at widths reachable in the run. -/
def Tariff.FastThrough (r : Tariff) (width allowance : ℕ) : Prop :=
  ∀ b≤width, r.mulCost b≤allowance*b ∧ r.divCost b≤allowance*b

theorem trace_cost_le (r : Tariff) (a B : ℕ) (hword : 1≤r.wordCost)
    (fast : r.FastThrough B a) (t : Trace) (width : t.capacity≤B) :
    t.cost r≤r.wordCost*t.regular+a*t.capacity := by
  induction t with
  | empty => simp [Trace.cost,Trace.regular,Trace.capacity]
  | words n => simp [Trace.cost,Trace.regular,Trace.capacity]
  | linear b =>
    simp only [Trace.cost,Trace.regular,Trace.capacity,mul_zero,add_zero]
    simpa using Nat.mul_le_mul_right b hword
  | multiply b =>
    simpa [Trace.cost,Trace.regular,Trace.capacity] using (fast b width).1
  | divrem b =>
    simpa [Trace.cost,Trace.regular,Trace.capacity] using (fast b width).2
  | seq first second ih₁ ih₂ =>
    have h₁ : first.capacity≤B := by simpa [Trace.capacity] using
      (Nat.le_add_right first.capacity second.capacity).trans width
    have h₂ : second.capacity≤B := by simpa [Trace.capacity] using
      (Nat.le_add_left second.capacity first.capacity).trans width
    simp only [Trace.cost,Trace.regular,Trace.capacity,Nat.mul_add]
    omega

structure Run (α : Type) where
  value : α
  trace : Trace

/-- This cost is attached to each executed instruction. Fetch and updates
belong to the word-instruction tariff. -/
def runWords {width : ℕ} (program : Array (Instruction width)) :
    ℕ → State width → Run (State width)
  | 0, s => ⟨s,.empty⟩
  | fuel+1, s =>
    match step program s with
    | none => ⟨s,.words 1⟩
    | some next =>
      let rest := runWords program fuel next
      ⟨rest.value,.words 1 thenᵣ rest.trace⟩

theorem run_words_cost {width : ℕ} (program : Array (Instruction width))
    (r : Tariff) (fuel : ℕ) (initial : State width) :
    (runWords program fuel initial).trace.cost r≤r.wordCost*fuel := by
  induction fuel generalizing initial with
  | zero => simp [runWords,Trace.cost]
  | succ fuel ih =>
    cases h : step program initial with
    | none => simp [runWords,h,Trace.cost,Nat.mul_succ]
    | some next =>
      have hh := ih next
      simp [runWords,h,Trace.cost,Nat.mul_succ]
      omega

/-- A concrete lowering of one histogram increment. Register zero holds the
bin address. The other two registers are scratch. -/
def bumpBinProgram (width : ℕ) : Array (Instruction (width+1)) :=
  #[.load 1 0,.const 2 ⟨1,by
      rw [pow_succ]
      have h : 1≤(2:ℕ)^width := Nat.one_le_pow _ _ (by decide)
      omega⟩,.add 1 1 2,.store 0 1]

theorem bump_bin_memory (width : ℕ) (s : State (width+1)) (start : s.pc=0)
    (address : Word (width+1)) :
    (runWords (bumpBinProgram width) 4 s).value.memory address=
      if address=s.registers 0 then toWord (width+1) ((s.memory address).val+1)
      else s.memory address := by
  rcases s with ⟨pc,regs,mem⟩
  change pc=0 at start
  subst pc
  by_cases h : address=regs 0
  · subst address
    rfl
  · change _=if address=regs 0 then _ else _
    rw [if_neg h]
    change (if address=regs 0 then _ else mem address)=mem address
    rw [if_neg h]

/-- These are arithmetic requests in the reference RAM semantics. The stored
capacity is computed from the two operands. -/
def multiply (x y : ℕ) : Run ℕ :=
  ⟨x*y,.multiply (max (naturalBits x) (naturalBits y))⟩

def remainder (x y : ℕ) : Run ℕ :=
  ⟨x%y,.divrem (max (naturalBits x) (naturalBits y))⟩

/-- The implementation-side contract for the two reference instructions.
The cost component must come from the selected backend's own execution semantics. -/
structure ArithmeticBackend where
  mul : ℕ → ℕ → ℕ × ℕ
  quotRem : ℕ → ℕ → (ℕ × ℕ) × ℕ
  mulCorrect : ∀ x y, (mul x y).1=x*y
  quotRemCorrect : ∀ x y, (quotRem x y).1=(x/y,x%y)

def ArithmeticBackend.Realizes (backend : ArithmeticBackend) (r : Tariff) (B : ℕ) : Prop :=
  ∀ x y, let width := max (naturalBits x) (naturalBits y)
    width≤B → (backend.mul x y).2≤r.mulCost width ∧
      (backend.quotRem x y).2≤r.divCost width

theorem backend_primitives_refine (backend : ArithmeticBackend) (r : Tariff) (B : ℕ)
    (h : backend.Realizes r B) (x y : ℕ)
    (hw : max (naturalBits x) (naturalBits y)≤B) :
    (backend.mul x y).1=(multiply x y).value ∧
    (backend.quotRem x y).1.2=(remainder x y).value ∧
    (backend.mul x y).2≤(multiply x y).trace.cost r ∧
    (backend.quotRem x y).2≤(remainder x y).trace.cost r := by
  obtain ⟨hm,hd⟩ := h x y hw
  exact ⟨backend.mulCorrect x y,congrArg Prod.snd (backend.quotRemCorrect x y),hm,hd⟩

/-- A per-bit polylogarithmic routine always has a finite linear allowance
on executions whose capacities are at most B. -/
theorem polylog_tariff_fast_through (r : Tariff) (B coefficient degree : ℕ)
    (hm : ∀ b≤B, r.mulCost b≤coefficient*(b.log2+1)^degree*b)
    (hd : ∀ b≤B, r.divCost b≤coefficient*(b.log2+1)^degree*b) :
    r.FastThrough B (coefficient*(B.log2+1)^degree) := by
  intro b hb
  have hl : b.log2≤B.log2 := by
    by_cases hzero : b=0
    · simp [hzero]
    · exact (Nat.le_log2 (by omega : B≠0)).mpr ((Nat.log2_self_le hzero).trans hb)
  have hp := Nat.pow_le_pow_left (show b.log2+1≤B.log2+1 by omega) degree
  have hh := Nat.mul_le_mul_right b (Nat.mul_le_mul_left coefficient hp)
  exact ⟨(hm b hb).trans hh,(hd b hb).trans hh⟩



/-- A multiword digit concatenation: recurse on both halves, then shift and
add. The charge includes the control and the touched bit lengths. -/
private def packRun (width : ℕ) (atDigit : ℕ → ℕ) : ℕ → ℕ → Run ℕ
  | 0, offset => ⟨atDigit offset,.words 1 thenᵣ .linear (naturalBits (atDigit offset))⟩
  | depth+1, offset =>
    let lo := packRun width atDigit depth offset
    let hi := packRun width atDigit depth (offset+2^depth)
    let half := width*2^depth
    let shifted := hi.value <<< half
    let combined := lo.value+shifted
    ⟨combined,lo.trace thenᵣ hi.trace thenᵣ .words 4 thenᵣ
      .linear (naturalBits shifted+naturalBits combined)⟩

private theorem pack_run_refines (width : ℕ) (atDigit : ℕ → ℕ)
    (depth offset : ℕ) (hw : 0<width) (hf : ∀ i<2^depth, atDigit (offset+i)<2^width) :
    let r := packRun width atDigit depth offset
    r.value=(packDigits width atDigit depth offset).1 ∧ r.value<2^(width*2^depth) ∧
      r.trace.regular≤4*(packDigits width atDigit depth offset).2 ∧ r.trace.capacity=0 := by
  induction depth generalizing offset with
  | zero =>
    have h : atDigit offset<2^width := by simpa using hf 0 (by simp)
    have hb := natural_bits_le hw h
    exact ⟨rfl,by simpa [packRun] using h,by simp [packRun,packDigits,Trace.regular]; omega,rfl⟩
  | succ depth ih =>
    have hleft (i : ℕ) (hi : i<2^depth) : atDigit (offset+i)<2^width :=
      hf _ (by rw [pow_succ]; omega)
    have hright (i : ℕ) (hi : i<2^depth) : atDigit ((offset+2^depth)+i)<2^width := by
      rw [Nat.add_assoc]
      apply hf
      rw [pow_succ]
      omega
    obtain ⟨ha,hal,hb,hc⟩ := ih offset hleft
    obtain ⟨hd,hhr,he,hf⟩ := ih (offset+2^depth) hright
    let half := width*2^depth
    let lo := (packRun width atDigit depth offset).value
    let hi := (packRun width atDigit depth (offset+2^depth)).value
    have hw' : width*2^(depth+1)=2*half := by dsimp [half]; rw [pow_succ]; ring
    have hp : 0<half := by dsimp [half]; positivity
    have hcombined : lo+(hi <<< half)<2^(2*half) := by
      rw [Nat.shiftLeft_eq,Nat.mul_comm hi,show 2*half=half+half by omega]
      exact mask_concat_lt _ _ _ _ hal hhr
    have hcb := natural_bits_le (by omega : 0<2*half) hcombined
    have hsb := natural_bits_le (by omega : 0<2*half)
      (lt_of_le_of_lt (Nat.le_add_left (hi <<< half) lo) hcombined)
    refine ⟨?_,?_,?_,?_⟩
    · simp only [packRun,packDigits,ha,hd]
    · change lo+(hi <<< half)<2^(width*2^(depth+1))
      rwa [hw']
    · simp only [packRun,packDigits,Trace.regular,hw']
      change (packRun width atDigit depth offset).trace.regular+
        ((packRun width atDigit depth (offset+2^depth)).trace.regular+
          (4+(naturalBits (hi <<< half)+naturalBits (lo+(hi <<< half)))))≤_
      omega
    · simp [packRun,Trace.capacity,hc,hf]

private def unpackRun (width : ℕ) : ℕ → ℕ → Run DigitTree
  | 0, value => ⟨.digit (value &&& ((1 <<< width)-1)),.words 2 thenᵣ .linear (width+naturalBits value)⟩
  | depth+1, value =>
    let half := width*2^depth
    let lo := unpackRun width depth (value &&& ((1 <<< half)-1))
    let hi := unpackRun width depth (value >>> half)
    ⟨.branch lo.value hi.value,
      lo.trace thenᵣ hi.trace thenᵣ .words 4 thenᵣ .linear (4*half+naturalBits value)⟩

private theorem unpack_run_refines (width depth value : ℕ) (hw : 0<width)
    (hf : value<2^(width*2^depth)) :
    let r := unpackRun width depth value
    r.value=(unpackDigits width depth value).1 ∧
      r.trace.regular≤5*(unpackDigits width depth value).2 ∧ r.trace.capacity=0 := by
  induction depth generalizing value with
  | zero =>
    have hh : value<2^width := by simpa using hf
    have hb := natural_bits_le hw hh
    simp [unpackRun,unpackDigits,Trace.regular,Trace.capacity]
    omega
  | succ depth ih =>
    let half := width*2^depth
    have hwidth : width*2^(depth+1)=2*half := by dsimp [half]; rw [pow_succ]; ring
    have hp : 0<half := by dsimp [half]; positivity
    rw [hwidth] at hf
    have hv := natural_bits_le (by omega : 0<2*half) hf
    have hlo : value &&& ((1 <<< half)-1)<2^half := by
      rw [Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by positivity)
    have hhi : value >>> half<2^half := by
      rw [Nat.shiftRight_eq_div_pow]
      apply (Nat.div_lt_iff_lt_mul (by positivity : 0<(2:ℕ)^half)).mpr
      rw [← pow_add,show half+half=2*half by omega]
      exact hf
    obtain ⟨ha,hb,hc⟩ := ih (value &&& ((1 <<< half)-1)) hlo
    obtain ⟨hd,he,hf⟩ := ih (value >>> half) hhi
    dsimp only [half] at ha hb hc hd he hf hp
    simp only [unpackRun,unpackDigits,Trace.regular,Trace.capacity,ha,hd,hc,hf,hwidth,
      true_and,and_true]
    dsimp only [half] at hv ⊢
    omega

private def binsRun : List ℕ → Array ℕ → Run (Array ℕ)
  | [], bins => ⟨bins,.empty⟩
  | key::rest, bins =>
    let run := binsRun rest (bins.setIfInBounds key (binValue bins key+1))
    ⟨run.value,.words 4 thenᵣ run.trace⟩

private theorem bins_run_refines (keys : List ℕ) (bins : Array ℕ) :
    let r := binsRun keys bins
    r.value=incrementBins keys bins ∧ r.trace.regular=4*keys.length ∧ r.trace.capacity=0 := by
  induction keys generalizing bins with
  | nil => simp [binsRun,incrementBins,Trace.regular,Trace.capacity]
  | cons key rest ih =>
    obtain ⟨ha,hb,hc⟩ := ih (bins.setIfInBounds key (binValue bins key+1))
    simp only [binsRun,incrementBins,Trace.regular,Trace.capacity,ha,hb,hc,List.length_cons,true_and,and_true,eq_self]
    omega

private def operandRun (width depth : ℕ) (keys : List ℕ) : Run ℕ :=
  let size := 2^depth
  let bins := binsRun keys (Array.replicate size 0)
  let packed := packRun width (binValue bins.value) depth 0
  ⟨packed.value,.words size thenᵣ bins.trace thenᵣ packed.trace⟩

private theorem operand_run_refines (width depth : ℕ) (keys : List ℕ) (hw : 0<width)
    (hk : keys.length<2^width) :
    let r := operandRun width depth keys
    r.value=(packedOperand width depth keys).1 ∧
      r.trace.regular≤2^depth+4*keys.length+4*(packedOperand width depth keys).2 ∧
      r.trace.capacity=0 := by
  obtain ⟨ha,hb,hc⟩ := bins_run_refines keys (Array.replicate (2^depth) 0)
  have hfit (i : ℕ) (hi : i<2^depth) :
      binValue (incrementBins keys (Array.replicate (2^depth) 0)) (0+i)<2^width := by
    rw [Nat.zero_add,bin_value_counts _ _ _ hi]
    exact List.count_le_length.trans_lt hk
  obtain ⟨hd,_,he,hf⟩ := pack_run_refines width
    (binValue (incrementBins keys (Array.replicate (2^depth) 0))) depth 0 hw hfit
  simp only [operandRun,packedOperand,Trace.regular,Trace.capacity,ha,hb,hc,hd,hf,true_and,and_true,eq_self]
  omega

private def packedPairRun (depth : ℕ) (xs ys : List ℕ) : Run DigitTree :=
  let width := packedWidth xs ys
  let x := operandRun width depth xs
  let y := operandRun width depth ys
  let product := multiply x.value y.value
  let out := unpackRun width (depth+1) product.value
  ⟨out.value,x.trace thenᵣ y.trace thenᵣ product.trace thenᵣ out.trace⟩

/-- Replay the actual packed convolution as word updates, linear-width
shifts and one multiplication. The existing digit and operand bills
dominate the two independent trace counters. -/
private theorem packed_pair_run_refines (depth : ℕ) (xs ys : List ℕ) :
    let r := packedPairRun depth xs ys
    let old := packedPairCounts depth xs ys
    r.value=old.digits ∧ r.trace.regular≤5*(old.rowVisits+old.digitWork) ∧
      r.trace.capacity≤old.operandBits := by
  let w := packedWidth xs ys
  have hw : 0<w := Nat.succ_pos _
  have hfirst : xs.length≤packedMass xs ys := by unfold packedMass; nlinarith
  have hsecond : ys.length≤packedMass xs ys := by unfold packedMass; nlinarith
  obtain ⟨ha,hb,hc⟩ := operand_run_refines w depth xs hw
    (hfirst.trans_lt (packed_width_safe xs ys))
  obtain ⟨hd,he,hf⟩ := operand_run_refines w depth ys hw
    (hsecond.trans_lt (packed_width_safe xs ys))
  let x := (packedOperand w depth xs).1
  let y := (packedOperand w depth ys).1
  obtain ⟨hx,hy,hxy⟩ := packed_operands_fit depth xs ys
  have hfit : x*y<2^(w*2^(depth+1)) := by
    rw [show w*2^(depth+1)=2*(w*2^depth) by rw [pow_succ]; ring]
    exact hxy
  obtain ⟨hg,hh,hi⟩ := unpack_run_refines w (depth+1) (x*y) hw hfit
  have hbits : 0<w*2^depth := by positivity
  have hmul : max (naturalBits x) (naturalBits y)≤w*2^depth :=
    max_le (natural_bits_le hbits hx) (natural_bits_le hbits hy)
  simp only [packedPairRun,packedPairCounts,multiply,Trace.regular,Trace.capacity]
  change _ ∧ _ ∧ _≤w*2^depth
  change (operandRun w depth xs).value=x at ha
  change (operandRun w depth ys).value=y at hd
  change (unpackRun w (depth+1)
      ((operandRun w depth xs).value*(operandRun w depth ys).value)).value=_ ∧ _ ∧ _
  rw [ha,hd,hg,hc,hf,hi]
  refine ⟨?_,?_,?_⟩
  · rfl
  · change (operandRun w depth xs).trace.regular+
      ((operandRun w depth ys).trace.regular+(0+(unpackRun w (depth+1) (x*y)).trace.regular))≤
        5*((xs.length+ys.length)+(2*2^depth+(packedOperand w depth xs).2+
          (packedOperand w depth ys).2+(unpackDigits w (depth+1) (x*y)).2))
    omega
  · simpa using hmul

private def Allocated {α : Type} : ProductTree α → Prop
  | .empty => True
  | .leaf _ _ bits => 0<bits
  | .branch lo hi _ bits => 0<bits ∧ Allocated lo ∧ Allocated hi

private theorem tree_value_bits {α : Type} (t : ProductTree α) (ht : t.valid) :
    naturalBits t.value≤t.bits+1 := by
  apply natural_bits_le (by omega)
  rw [pow_succ]
  have hp : 0<(2:ℕ)^t.bits := by positivity
  exact (product_tree_fits t ht).trans_lt (by omega)

private def productRun {α : Type} : ℕ → List (α × ℕ) → Run (ProductTree α)
  | _, [] => ⟨.empty,.empty⟩
  | 0, a::_ | _+1, [a] =>
    let bits := naturalBits a.2
    ⟨.leaf a.1 a.2 bits,.linear bits⟩
  | depth+1, a::b::rest =>
    let xs := a::b::rest
    let halves := xs.splitAt ((xs.length+1)/2)
    let lo := productRun depth halves.1
    let hi := productRun depth halves.2
    let product := multiply lo.value.value hi.value.value
    let bits := lo.value.bits+hi.value.bits
    ⟨.branch lo.value hi.value product.value bits,
      .words (2*xs.length) thenᵣ lo.trace thenᵣ hi.trace thenᵣ product.trace⟩

private theorem product_run_refines {α : Type} (depth : ℕ) (xs : List (α × ℕ)) :
    let r := productRun depth xs
    let built := buildProducts depth xs
    r.value=built.1 ∧ r.value.valid ∧ Allocated r.value ∧ (xs≠[] → 0<r.value.bits) ∧
      r.trace.regular≤built.2 ∧ r.trace.capacity≤built.2 := by
  induction depth generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [productRun,buildProducts,ProductTree.valid,Allocated,Trace.regular,Trace.capacity]
    | cons a rest => simp [productRun,buildProducts,ProductTree.valid,ProductTree.bits,Allocated,
        Trace.regular,Trace.capacity,natural_bits_pos]
  | succ depth ih =>
    cases xs with
    | nil => simp [productRun,buildProducts,ProductTree.valid,Allocated,Trace.regular,Trace.capacity]
    | cons a rest =>
      cases rest with
      | nil => simp [productRun,buildProducts,ProductTree.valid,ProductTree.bits,Allocated,
          Trace.regular,Trace.capacity,natural_bits_pos]
      | cons b rest =>
        let xs := a::b::rest
        let split := xs.splitAt ((xs.length+1)/2)
        let lo := productRun depth split.1
        let hi := productRun depth split.2
        obtain ⟨hl,hvl,hal,hbl,hwl,hcl⟩ := ih split.1
        obtain ⟨hh,hvh,hah,_,hwh,hch⟩ := ih split.2
        change lo.value=(buildProducts depth split.1).1 at hl
        change hi.value=(buildProducts depth split.2).1 at hh
        change lo.value.valid at hvl
        change hi.value.valid at hvh
        change Allocated lo.value at hal
        change Allocated hi.value at hah
        change split.1≠[] → 0<lo.value.bits at hbl
        change lo.trace.regular≤(buildProducts depth split.1).2 at hwl
        change hi.trace.regular≤(buildProducts depth split.2).2 at hwh
        change lo.trace.capacity≤(buildProducts depth split.1).2 at hcl
        change hi.trace.capacity≤(buildProducts depth split.2).2 at hch
        have hsplit : split.1≠[] := by
          intro he
          have hk := congrArg List.length he
          simp only [split,List.splitAt_eq,List.length_take,List.length_nil] at hk
          simp only [xs,List.length_cons] at hk
          omega
        have hbit := hbl hsplit
        have hwidth :
            max (naturalBits lo.value.value) (naturalBits hi.value.value)≤
              lo.value.bits+hi.value.bits+2*xs.length := by
          have ha := tree_value_bits lo.value hvl
          have hb := tree_value_bits hi.value hvh
          have hx : 0<xs.length := by simp [xs]
          exact max_le (by omega) (by omega)
        let tree := ProductTree.branch lo.value hi.value (lo.value.value*hi.value.value)
          (lo.value.bits+hi.value.bits)
        have ht : tree.valid := ⟨hvl,hvh,rfl,rfl⟩
        have hp : 0<lo.value.bits+hi.value.bits := by omega
        have ha : Allocated tree := ⟨hp,hal,hah⟩
        refine ⟨?_,ht,ha,fun _ => hp,?_,?_⟩
        · change tree=ProductTree.branch (buildProducts depth split.1).1 (buildProducts depth split.2).1
            ((buildProducts depth split.1).1.value*(buildProducts depth split.2).1.value)
            ((buildProducts depth split.1).1.bits+(buildProducts depth split.2).1.bits)
          dsimp only [tree]
          rw [hl,hh]
        · change 2*xs.length+(lo.trace.regular+(hi.trace.regular+0))≤
            (buildProducts depth split.1).2+(buildProducts depth split.2).2+
              ((buildProducts depth split.1).1.bits+(buildProducts depth split.2).1.bits)+2*xs.length
          omega
        · change 0+(lo.trace.capacity+(hi.trace.capacity+
            max (naturalBits lo.value.value) (naturalBits hi.value.value)))≤
              (buildProducts depth split.1).2+(buildProducts depth split.2).2+
              ((buildProducts depth split.1).1.bits+(buildProducts depth split.2).1.bits)+2*xs.length
          rw [← hl,← hh]
          omega

private def remainderRun {α : Type} : ProductTree α → ℕ → Run (List (α × ℕ))
  | .empty, _ => ⟨[],.empty⟩
  | .leaf tag _ _, x => ⟨[(tag,x)],.words 1⟩
  | .branch lo hi _ _, x =>
    let lrem := remainder x lo.value
    let hrem := remainder x hi.value
    let lrows := remainderRun lo lrem.value
    let hrows := remainderRun hi hrem.value
    let output := appendVisited hrows.value lrows.value
    ⟨output.1,.words (output.2+1) thenᵣ lrem.trace thenᵣ hrem.trace thenᵣ
      lrows.trace thenᵣ hrows.trace⟩

private theorem remainder_run_refines {α : Type} (t : ProductTree α) (x : ℕ)
    (hv : t.valid) (ha : Allocated t) (ht : 0<t.value) (hx : x<t.value) :
    let r := remainderRun t x
    r.value=(remainderPass t x).1 ∧ r.trace.regular≤(remainderPass t x).2 ∧
      r.trace.capacity≤2*(remainderPass t x).2 := by
  induction t generalizing x with
  | empty => simp [remainderRun,remainderPass,Trace.regular,Trace.capacity]
  | leaf tag value bits =>
    change 0<bits at ha
    simpa [remainderRun,remainderPass,Trace.regular,Trace.capacity] using ha
  | branch lo hi value bits ihl ihh =>
    obtain ⟨hvl,hvh,hvalue,hbits⟩ := hv
    obtain ⟨hpos,hal,hah⟩ := ha
    change 0<value at ht
    change x<value at hx
    have hl : 0<lo.value := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h,zero_mul] at hvalue
      omega
    have hh : 0<hi.value := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h,mul_zero] at hvalue
      omega
    obtain ⟨hlv,hlw,hlc⟩ := ihl (x%lo.value) hvl hal hl (Nat.mod_lt _ hl)
    obtain ⟨hhv,hhw,hhc⟩ := ihh (x%hi.value) hvh hah hh (Nat.mod_lt _ hh)
    have hpow : x<2^bits := hx.trans_le (product_tree_fits (.branch lo hi value bits)
      ⟨hvl,hvh,hvalue,hbits⟩)
    have hX := natural_bits_le hpos hpow
    have hL := tree_value_bits lo hvl
    have hH := tree_value_bits hi hvh
    have hlmax : max (naturalBits x) (naturalBits lo.value)≤bits+1 := max_le (by omega) (by omega)
    have hhmax : max (naturalBits x) (naturalBits hi.value)≤bits+1 := max_le (by omega) (by omega)
    simp only [remainderRun,remainderPass,remainder,Trace.regular,Trace.capacity,hlv,hhv,eq_self,true_and]
    omega

private def batchRemainderRun {α : Type} (t : ProductTree α) (n : ℕ) : Run (List (α × ℕ)) :=
  let root := remainder n t.value
  let rows := remainderRun t root.value
  ⟨rows.value,.linear (naturalBits n) thenᵣ root.trace thenᵣ rows.trace⟩

private theorem batch_remainder_run_refines {α : Type} (t : ProductTree α) (n : ℕ)
    (hv : t.valid) (ha : Allocated t) (ht : 0<t.value) :
    let r := batchRemainderRun t n
    r.value=(batchedRemainders t n).1 ∧
    r.trace.regular≤(batchedRemainders t n).2 ∧
    r.trace.capacity≤2*(batchedRemainders t n).2 := by
  obtain ⟨he,hw,hc⟩ := remainder_run_refines t (n%t.value) hv ha ht (Nat.mod_lt _ ht)
  have hp := natural_bits_pos n
  have hT := tree_value_bits t hv
  have hmax : max (naturalBits n) (naturalBits t.value)≤naturalBits n+t.bits :=
    max_le (by omega) (by omega)
  simp only [batchRemainderRun,batchedRemainders,remainder,Trace.regular,Trace.capacity,he,eq_self,true_and]
  omega



def Trace.concat : List Trace → Trace
  | [] => .empty
  | t::ts => t thenᵣ Trace.concat ts

private theorem regular_concat_map {α : Type} (xs : List α) (f : α → Trace) (g : α → ℕ)
    (h : ∀ x∈xs, (f x).regular≤g x) :
    (Trace.concat (xs.map f)).regular≤(xs.map g).sum := by
  induction xs with
  | nil => simp [Trace.concat,Trace.regular]
  | cons x rest ih =>
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

private theorem capacity_concat_map {α : Type} (xs : List α) (f : α → Trace) (g : α → ℕ)
    (h : ∀ x∈xs, (f x).capacity≤g x) :
    (Trace.concat (xs.map f)).capacity≤(xs.map g).sum := by
  induction xs with
  | nil => simp [Trace.concat,Trace.capacity]
  | cons x rest ih =>
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

private def histogramRun {p : ℕ} {α β : Type} (j : ℕ)
    (aRank : β → ℕ) (bRank : α → ℕ) (aKey : β → ℤ) (bKey : α → ℤ)
    (outer : List β) (inner : List α) : Run (Array ℕ) :=
  let xs := outer.map (fun a => histogramKey p (aRank a) (aKey a))
  let ys := inner.map (fun b => histogramKey p (bRank b) (bKey b))
  let d := histogramDepth p j
  let packed := packedPairRun d xs ys
  let bins := Array.ofFn (fun r : Fin p =>
    readDigit packed.value (d+1) (bucketKey (2*p) j r.val)+
      readDigit packed.value (d+1) (bucketKey (2*p) j (r.val+p)))
  ⟨bins,.words (2*(outer.length+inner.length)) thenᵣ packed.trace thenᵣ
    .words (p*(2*(d+2)+packedWidth xs ys+2))⟩

private theorem histogram_run_refines {p : ℕ} {α β : Type} (j : ℕ)
    (aRank : β → ℕ) (bRank : α → ℕ) (aKey : β → ℤ) (bKey : α → ℤ)
    (outer : List β) (inner : List α) :
    let r := histogramRun (p := p) j aRank bRank aKey bKey outer inner
    let old := buildRankedHistogram (p := p) j aRank bRank aKey bKey outer inner
    r.value=old.bins ∧ r.trace.regular≤5*(old.rowVisits+old.digitWork) ∧
      r.trace.capacity≤old.operandBits := by
  let xs := outer.map (fun a => histogramKey p (aRank a) (aKey a))
  let ys := inner.map (fun b => histogramKey p (bRank b) (bKey b))
  let d := histogramDepth p j
  let q := p*(2*(d+2)+packedWidth xs ys+2)
  let raw := packedPairCounts d xs ys
  obtain ⟨he,hw,hc⟩ := packed_pair_run_refines d xs ys
  have hr : raw.rowVisits=outer.length+inner.length := by
    simp [raw,packedPairCounts,xs,ys]
  change (Array.ofFn (fun r : Fin p =>
      readDigit (packedPairRun d xs ys).value (d+1) (bucketKey (2*p) j r.val)+
        readDigit (packedPairRun d xs ys).value (d+1) (bucketKey (2*p) j (r.val+p))))=
        Array.ofFn (fun r : Fin p =>
        readDigit raw.digits (d+1) (bucketKey (2*p) j r.val)+
          readDigit raw.digits (d+1) (bucketKey (2*p) j (r.val+p))) ∧ _ ∧ _
  rw [he]
  refine ⟨rfl,?_,?_⟩
  · change 2*(outer.length+inner.length)+((packedPairRun d xs ys).trace.regular+q)≤
      5*(3*raw.rowVisits+(raw.digitWork+q))
    change (packedPairRun d xs ys).trace.regular≤5*(raw.rowVisits+raw.digitWork) at hw
    omega
  · simpa only [histogramRun,Trace.capacity,zero_add,add_zero,buildRankedHistogram] using hc

private def coverHistogramRun {p : ℕ} (row : CoverRow p) : Run (Array ℕ) :=
  histogramRun (p := p) 0 (fun _ => 0) (fun _ => 0) (fun y => (y.val:ℤ))
    (fun y => (y.val:ℤ)) row.pending row.support

private theorem cover_histogram_run_refines {p : ℕ} (row : CoverRow p) :
    let r := coverHistogramRun row
    let h := coverGainHistogram row
    r.value=h.bins ∧ r.trace.regular≤5*(h.rowVisits+h.digitWork) ∧
      r.trace.capacity≤h.operandBits :=
  histogram_run_refines 0 _ _ _ _ _ _

private def histogramCalls {p : ℕ} (rows : List (CoverRow p)) : Trace :=
  Trace.concat (rows.map fun row => (coverHistogramRun row).trace)

private theorem histogram_calls_bound {p : ℕ} (rows : List (CoverRow p)) :
    let tables := rows.map coverGainHistogram
    (histogramCalls rows).regular≤5*(tables.map (fun t => t.rowVisits+t.digitWork)).sum ∧
      (histogramCalls rows).capacity≤(tables.map PackedHistogram.operandBits).sum := by
  constructor
  · rw [List.map_map,← List.sum_map_mul_left]
    apply regular_concat_map
    intro row _
    exact (cover_histogram_run_refines row).2.1
  · rw [List.map_map]
    apply capacity_concat_map
    intro row _
    exact (cover_histogram_run_refines row).2.2

/-- Replay the selected cover rounds. Each convolution is expanded separately.
The residue scans and list traversals use counted word blocks. -/
private def coverLoopTrace {p : ℕ} [NeZero p] : ℕ → List (CoverRow p) → Trace
  | 0, rows => .words (coverCheckWork rows)
  | fuel+1, rows =>
    let mass := pendingMass rows
    if mass=0 then .words (coverCheckWork rows)
    else
      let tables := rows.map coverGainHistogram
      let best := coverBest (p := p) mass tables
      .words (coverCheckWork rows) thenᵣ histogramCalls rows thenᵣ
        .words ((p+1)*(2+2*rows.length)+mass+8*rows.length) thenᵣ
        coverLoopTrace fuel (rows.map (·.removeHits best))

private theorem cover_loop_trace_bounds {p : ℕ} [NeZero p] (fuel : ℕ) (rows : List (CoverRow p)) :
    (coverLoopTrace fuel rows).regular≤5*(greedyCoverLoop fuel rows).visits ∧
      (coverLoopTrace fuel rows).capacity≤(greedyCoverLoop fuel rows).operandBits := by
  induction fuel generalizing rows with
  | zero =>
    simp only [coverLoopTrace,greedyCoverLoop,Trace.regular,Trace.capacity,le_refl,and_true]
    omega
  | succ fuel ih =>
    by_cases hz : pendingMass rows=0
    · simp only [coverLoopTrace,greedyCoverLoop,hz,if_pos,Trace.regular,Trace.capacity,le_refl,and_true]
      omega
    · obtain ⟨hr,hc⟩ := histogram_calls_bound rows
      obtain ⟨hl,ht⟩ := ih (rows.map
        (·.removeHits (coverBest (p := p) (pendingMass rows) (rows.map coverGainHistogram))))
      simp only [coverLoopTrace,greedyCoverLoop,hz,if_false,Trace.regular,Trace.capacity,coverRoundWork]
      omega

private def coverTrace {p : ℕ} [NeZero p] (weights : List ℤ) (j : ℕ) : Trace :=
  let setup := initialCoverRows p weights j
  .words ((setup.map Prod.snd).sum+3*setup.length) thenᵣ
    coverLoopTrace (greedyCoverRounds weights.length j p) (setup.map Prod.fst)

theorem cover_trace_bounds {p : ℕ} [NeZero p] (weights : List ℤ) (j : ℕ) :
    let t := coverTrace (p := p) weights j
    let g := greedyHammingCover (p := p) weights j
    t.regular≤5*g.visits ∧ t.capacity≤g.operandBits := by
  obtain ⟨hr,hc⟩ := cover_loop_trace_bounds (greedyCoverRounds weights.length j p)
    ((initialCoverRows p weights j).map Prod.fst)
  simp only [coverTrace,greedyHammingCover,Trace.regular,Trace.capacity]
  exact ⟨by omega,by simpa using hc⟩



private def squareRun (p : ℕ) : ℕ → ℕ → Run ℕ
  | 0, _ => ⟨1,.words 1⟩
  | fuel+1, e =>
    if e=0 then ⟨1,.words 1⟩ else
      let half := squareRun p fuel (e/2)
      let sq := multiply half.value half.value
      let trace := .words 4 thenᵣ half.trace thenᵣ sq.trace
      if e%2=0 then ⟨sq.value,trace⟩ else
        let odd := multiply sq.value p
        ⟨odd.value,trace thenᵣ odd.trace⟩

private theorem square_run_value (p fuel e : ℕ) :
    (squareRun p fuel e).value=(squarePower p fuel e).1 := by
  induction fuel generalizing e with
  | zero => rfl
  | succ fuel ih =>
    simp only [squareRun,squarePower]
    split
    · rfl
    · split <;> simp [multiply,ih]

private theorem square_run_regular (p fuel e : ℕ) :
    (squareRun p fuel e).trace.regular≤4*(squarePower p fuel e).2+1 := by
  induction fuel generalizing e with
  | zero => simp [squareRun,squarePower,Trace.regular]
  | succ fuel ih =>
    have h := ih (e/2)
    simp only [squareRun,squarePower]
    split
    · simp [Trace.regular]
    · split <;> simp only [multiply,Trace.regular] <;> omega

private theorem square_run_capacity (p fuel e cap : ℕ) (hp : 0<p)
    (he : e<2^fuel) (hc : 0<cap) (hcap : p^e<2^cap) :
    (squareRun p fuel e).trace.capacity≤cap*(squarePower p fuel e).2 := by
  induction fuel generalizing e with
  | zero => simp [squareRun,squarePower,Trace.capacity]
  | succ fuel ih =>
    by_cases hz : e=0
    · simp [squareRun,squarePower,hz,Trace.capacity]
    · have hh : e/2<2^fuel := by rw [pow_succ] at he; omega
      have hFit (i : ℕ) (hi : i≤e) : p^i<2^cap :=
        (Nat.pow_le_pow_right hp hi).trans_lt hcap
      have hHalf := hFit (e/2) (by omega)
      have hSq := hFit (e/2+e/2) (by omega)
      have hP := hFit 1 (by omega)
      have hv := (square_run_value p fuel (e/2)).trans (square_power_exact p fuel _ hh)
      have hr := ih (e/2) hh hHalf
      have hbHalf := natural_bits_le hc hHalf
      have hbSq := natural_bits_le hc hSq
      have hbP : naturalBits p≤cap := natural_bits_le hc (by simpa using hP)
      have hbOdd : max (naturalBits (p^(e/2)*p^(e/2))) (naturalBits p)≤cap := by
        rw [← pow_add]
        exact max_le hbSq hbP
      simp only [squareRun,squarePower,if_neg hz]
      split
      · simp only [multiply,Trace.capacity,hv,max_self,Nat.mul_add]
        omega
      · simp only [multiply,Trace.capacity,hv,max_self,Nat.mul_add]
        omega

private def probeRun (p residue i : ℕ) : Run Bool :=
  let power := squareRun p (exactDepth i) i
  let rem := remainder residue power.value
  ⟨rem.value==0,power.trace thenᵣ rem.trace⟩

private theorem probe_run_value (p residue i : ℕ) :
    (probeRun p residue i).value=(residue%primePower p i==0) := by
  simp only [probeRun,remainder,primePower,square_run_value]

private theorem probe_run_regular (p residue i D : ℕ) (hi : exactDepth i≤D) :
    (probeRun p residue i).trace.regular≤8*D+1 := by
  have h := square_run_regular p (exactDepth i) i
  have hs := (square_power_steps p (exactDepth i) i).trans (Nat.mul_le_mul_left 2 hi)
  simp only [probeRun,remainder,Trace.regular]
  omega

private theorem probe_run_capacity (p residue i D bits : ℕ) (hp : 0<p)
    (hi : exactDepth i≤D) (hb : 0<bits) (hR : residue<2^bits) (hP : p^i<2^bits) :
    (probeRun p residue i).trace.capacity≤(2*D+1)*bits := by
  have hc := square_run_capacity p (exactDepth i) i bits hp (exact_depth_fits i) hb hP
  have hs := (square_power_steps p (exactDepth i) i).trans (Nat.mul_le_mul_left 2 hi)
  have hh := hc.trans (Nat.mul_le_mul_left bits hs)
  have hm : max (naturalBits residue) (naturalBits (p^i))≤bits :=
    max_le (natural_bits_le hb hR) (natural_bits_le hb hP)
  simp only [probeRun,remainder,Trace.capacity,square_run_value,
    square_power_exact p (exactDepth i) i (exact_depth_fits i),Nat.add_mul]
  rw [Nat.mul_comm (2*D) bits]
  omega

private def searchRun (ok : ℕ → Run Bool) :
    ℕ → ℕ → ℕ → Run ℕ
  | 0, low, _ => ⟨low,.words 1⟩
  | fuel+1, low, high =>
    if low<high then
      let i := (low+high+1)/2
      let test := ok i
      let rest := if test.value then searchRun ok fuel i high
        else searchRun ok fuel low (i-1)
      ⟨rest.value,.words 5 thenᵣ test.trace thenᵣ rest.trace⟩
    else ⟨low,.words 1⟩

private theorem search_run_refines (ok : ℕ → Run Bool) (fuel low high R B : ℕ)
    (hr : ∀ i≤high, (ok i).trace.regular≤R)
    (hb : ∀ i≤high, (ok i).trace.capacity≤B) :
    let r := searchRun ok fuel low high
    let old := greatestPassing (fun i => (ok i).value) fuel low high
    r.value=old.1 ∧ r.trace.regular≤(R+5)*old.2+1 ∧ r.trace.capacity≤B*old.2 := by
  induction fuel generalizing low high with
  | zero => simp [searchRun,greatestPassing,Trace.regular,Trace.capacity]
  | succ fuel ih =>
    by_cases hl : low<high
    · let i := (low+high+1)/2
      have hi : i≤high := by dsimp [i]; omega
      have hi' : i-1≤high := by omega
      have hri := hr i hi
      have hbi := hb i hi
      by_cases ht : (ok i).value=true
      · obtain ⟨he,hw,hc⟩ := ih i high hr hb
        have hif : (ok ((low+high+1)/2)).value=true := ht
        dsimp only [i] at he hw hc hri hbi
        simp only [searchRun,greatestPassing,if_pos hl,hif,if_true,Trace.regular,Trace.capacity,Nat.mul_succ,he,eq_self,true_and]
        omega
      · obtain ⟨he,hw,hc⟩ := ih low (i-1) (fun k hk => hr k (hk.trans hi'))
          (fun k hk => hb k (hk.trans hi'))
        have hfalse : (ok i).value=false := Bool.eq_false_iff.mpr ht
        dsimp only [i] at he hw hc hri hbi
        have hif : (ok ((low+high+1)/2)).value=false := hfalse
        simp only [searchRun,greatestPassing,if_pos hl,hif,Bool.false_eq_true,if_false,Trace.regular,Trace.capacity,Nat.mul_succ,he,
          eq_self,true_and]
        omega
    · simp [searchRun,greatestPassing,hl,Trace.regular,Trace.capacity]



private def modulusRun (p e : ℕ) : Run ℕ := squareRun p (exactDepth e) e

private def contributionRun (cap charge p residue : ℕ) : Run ℕ :=
  if residue=0 then ⟨cap+1,.words 1⟩ else
    let b := cap/charge
    let search := searchRun (probeRun p residue) (exactDepth b) 0 b
    ⟨min (cap+1) (charge*search.value),.words 5 thenᵣ search.trace⟩

private theorem contribution_run_refines (a cap charge p residue : ℕ)
    (hp : 0<p) (hpX : p≤2^a) (hresidue : residue<primePower p (cap/charge+1)) :
    let r := contributionRun cap charge p residue
    r.value=clippedContribution cap charge p residue ∧
      r.trace.regular≤4*valuationWorkFactor a cap ∧
      r.trace.capacity≤valuationWorkFactor a cap := by
  let D := exactDepth (cap+1)
  let B := modulusBitCap a cap
  let b := cap/charge
  have hb : 0<B := by unfold B modulusBitCap; positivity
  have hFit (i : ℕ) (hi : i≤b+1) : p^i<2^B := by
    rw [← prime_power_exact]
    have hh := natural_fits_bits (primePower p i)
    exact hh.trans_le (Nat.pow_le_pow_right (by decide) (valuation_probe_capacity a cap charge p hpX i hi))
  have hR := hresidue.trans (by rw [prime_power_exact]; exact hFit (b+1) le_rfl)
  have hD₀ : exactDepth b≤D := Nat.clog_mono_right _ (by dsimp [b]; have := Nat.div_le_self cap charge; omega)
  have hD (i : ℕ) (hi : i≤b) : exactDepth i≤D :=
    (Nat.clog_mono_right _ (by omega : i+1≤b+1)).trans hD₀
  have hregular (i : ℕ) (hi : i≤b) :
      (probeRun p residue i).trace.regular≤8*D+1 := probe_run_regular p residue i D (hD i hi)
  have hcapacity (i : ℕ) (hi : i≤b) :
      (probeRun p residue i).trace.capacity≤(2*D+1)*B :=
    probe_run_capacity p residue i D B hp (hD i hi) hb hR (hFit i (by omega))
  obtain ⟨he,hr,hc⟩ := search_run_refines (probeRun p residue) (exactDepth b) 0 b
    (8*D+1) ((2*D+1)*B) hregular hcapacity
  simp only [probe_run_value] at he hr hc
  let old := greatestPassing (fun i => residue%primePower p i==0) (exactDepth b) 0 b
  have hs : old.2≤D := (greatest_passing_steps _ _ _ _).trans hD₀
  change (searchRun (probeRun p residue) (exactDepth b) 0 b).trace.regular≤
    (8*D+6)*old.2+1 at hr
  change (searchRun (probeRun p residue) (exactDepth b) 0 b).trace.capacity≤
    ((2*D+1)*B)*old.2 at hc
  have ht : valuationWorkFactor a cap=(2*D+4)*(D+2)*B := rfl
  have hunit : (2*D+4)*(D+2)≤valuationWorkFactor a cap := by
    rw [ht]
    simpa using Nat.mul_le_mul_left ((2*D+4)*(D+2)) (show 1≤B by omega)
  have h₁ : (8*D+6)*D+6≤4*((2*D+4)*(D+2)) := by nlinarith
  have h₂ : (2*D+1)*D≤(2*D+4)*(D+2) := by nlinarith
  by_cases hz : residue=0
  · simp only [contributionRun,clippedContribution,if_pos hz,Trace.regular,Trace.capacity,
      eq_self,true_and, Nat.zero_le, and_true]
    have hh : 4≤(2*D+4)*(D+2) := by nlinarith
    omega
  · simp only [contributionRun,clippedContribution,if_neg hz,Trace.regular,Trace.capacity]
    change min (cap+1) (charge*(searchRun (probeRun p residue) (exactDepth b) 0 b).value)=
      min (cap+1) (charge*old.1) ∧ _ ∧ _
    rw [show (searchRun (probeRun p residue) (exactDepth b) 0 b).value=old.1 from he]
    refine ⟨rfl,?_,?_⟩
    · have hh := Nat.mul_le_mul_left (8*D+6) hs
      have hmain := Nat.mul_le_mul_left 4 hunit
      change 5+(searchRun (probeRun p residue) (exactDepth b) 0 b).trace.regular≤_
      omega
    · change 0+(searchRun (probeRun p residue) (exactDepth b) 0 b).trace.capacity≤_
      rw [zero_add,ht]
      refine hc.trans ?_
      rw [Nat.mul_right_comm]
      exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ hs).trans h₂)

private theorem modulus_run_bounds (a cap charge p : ℕ)
    (hp : 0<p) (hpX : p≤2^a) :
    let r := modulusRun p (cap/charge+1)
    r.value=primePower p (cap/charge+1) ∧ r.trace.regular≤valuationWorkFactor a cap ∧
      r.trace.capacity≤valuationWorkFactor a cap := by
  let b := cap/charge+1
  let D := exactDepth (cap+1)
  let B := modulusBitCap a cap
  have hD : exactDepth b≤D := Nat.clog_mono_right _ (by dsimp [b]; have := Nat.div_le_self cap charge; omega)
  have hFit : p^b<2^B := by
    rw [← prime_power_exact]
    exact (natural_fits_bits _).trans_le
      (Nat.pow_le_pow_right (by decide) (valuation_probe_capacity a cap charge p hpX _ le_rfl))
  have hB : 1≤B := Nat.succ_pos _
  have hc := square_run_capacity p (exactDepth b) b B hp (exact_depth_fits b) hB hFit
  have hs := (square_power_steps p (exactDepth b) b).trans (Nat.mul_le_mul_left 2 hD)
  have hr := square_run_regular p (exactDepth b) b
  have ht : valuationWorkFactor a cap=(2*D+4)*(D+2)*B := rfl
  have h₁ : 8*D+1≤(2*D+4)*(D+2) := by nlinarith
  have h₂ : 2*D≤(2*D+4)*(D+2) := by nlinarith
  refine ⟨square_run_value _ _ _,?_,?_⟩
  · change (squareRun p (exactDepth b) b).trace.regular≤_
    rw [ht]
    have hupper : (2*D+4)*(D+2)≤(2*D+4)*(D+2)*B := by
      simpa using Nat.mul_le_mul_left ((2*D+4)*(D+2)) hB
    omega
  · change (squareRun p (exactDepth b) b).trace.capacity≤_
    rw [ht,Nat.mul_comm _ B]
    exact hc.trans (Nat.mul_le_mul_left B (hs.trans h₂))

private def primeLevelTrace (weights : List ℤ) (j r a cap : ℕ) (primes : List ℕ) : Trace :=
  let charge := chooseByDivision (weights.length-2*r) (j-r)
  let e := cap/charge+1
  let factors := levelFactors weights r
  let source := productRun (exactDepth factors.length) factors
  let powers := primes.map (fun p => modulusRun p e)
  let moduli := primes.map (fun p => (p,primePower p e))
  let bucket := productRun (exactDepth moduli.length) moduli
  let residues := batchRemainderRun bucket.value source.value.value
  let scores := residues.value.map (fun (p,rem) => contributionRun cap charge p rem)
  .words ((4*weights.length+6)*3^weights.length) thenᵣ source.trace thenᵣ
    Trace.concat (powers.map Run.trace) thenᵣ bucket.trace thenᵣ residues.trace thenᵣ
    Trace.concat (scores.map Run.trace) thenᵣ .words ((2^a+1)+2*primes.length)

private theorem sum_const_nat {α : Type} (xs : List α) (b : ℕ) :
    (xs.map (fun _ => b)).sum=xs.length*b := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [Nat.succ_mul,Nat.add_comm]

private theorem mul_list_pos (xs : List ℕ) (h : ∀ x∈xs, 0<x) : 0<xs.prod := by
  induction xs with
  | nil => simp
  | cons a as ih => exact Nat.mul_pos (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

private theorem regular_prime_combine (scan source powers bucket residues scores size count
    sourceBill bucketBill remainderBill primeBill : ℕ)
    (hs : source≤sourceBill) (hp : powers≤primeBill) (hb : bucket≤bucketBill)
    (hr : residues≤remainderBill) (hv : scores≤4*primeBill) (hn : count≤primeBill) :
    scan+(source+(powers+(bucket+(residues+(scores+(size+2*count))))))≤
      8*(scan+sourceBill+bucketBill+remainderBill+primeBill+size) := by omega

private theorem capacity_prime_combine (scan source powers bucket residues scores size
    sourceBill bucketBill remainderBill primeBill : ℕ)
    (hs : source≤sourceBill) (hp : powers≤primeBill) (hb : bucket≤bucketBill)
    (hr : residues≤2*remainderBill) (hv : scores≤primeBill) :
    0+(source+(powers+(bucket+(residues+(scores+0)))))≤
      2*(scan+sourceBill+bucketBill+remainderBill+primeBill+size) := by omega

private theorem prime_level_trace_bounds (weights : List ℤ) (j r a cap : ℕ)
    (primes : List ℕ) (hp : ∀ p∈primes, 0<p ∧ p≤2^a) :
    let t := primeLevelTrace weights j r a cap primes
    let stage := primeLevel weights j r a cap primes
    t.regular≤8*(stage.directionWork+stage.windowWork) ∧
      t.capacity≤2*(stage.directionWork+stage.windowWork) := by
  let charge := chooseByDivision (weights.length-2*r) (j-r)
  let e := cap/charge+1
  let factors := levelFactors weights r
  let source := productRun (exactDepth factors.length) factors
  let moduli := primes.map (fun p => (p,primePower p e))
  let bucket := productRun (exactDepth moduli.length) moduli
  let tree := (buildProducts (exactDepth moduli.length) moduli).1
  let x := (levelProducts weights r).1.value
  let scores := fun p : ℕ => (contributionRun cap charge p (x%primePower p e)).trace
  let powers := fun p : ℕ => (modulusRun p e).trace
  let dir := (4*weights.length+6)*3^weights.length
  let level := primeLevel weights j r a cap primes
  let V := valuationWorkFactor a cap
  let R := (batchedRemainders tree x).2
  obtain ⟨hsrc,_,_,_,hsr,hsc⟩ := product_run_refines (exactDepth factors.length) factors
  obtain ⟨ht,hv,ha,_,hbr,hbc⟩ := product_run_refines (exactDepth moduli.length) moduli
  change source.value=(levelProducts weights r).1 at hsrc
  change bucket.value=tree at ht
  change bucket.value.valid at hv
  change Allocated bucket.value at ha
  have hx : source.value.value=x := by rw [hsrc]
  rw [ht] at hv ha
  have hpos : 0<tree.value := by
    obtain ⟨_,hL,_⟩ := build_products_spec (exactDepth moduli.length) moduli
      (exact_depth_fits moduli.length).le
    rw [(product_tree_facts tree hv).1, hL]
    apply mul_list_pos
    intro b hb
    obtain ⟨⟨q,y⟩,hrow,rfl⟩ := List.mem_map.mp hb
    obtain ⟨p,hm,he⟩ := List.mem_map.mp hrow
    have hs := (Prod.mk.inj he).2
    rw [← hs,prime_power_exact]
    exact Nat.pow_pos (hp p hm).1
  obtain ⟨hvals,hrr,hrc⟩ := batch_remainder_run_refines tree x hv ha hpos
  have hrows := built_remainders_spec moduli x
  change (batchedRemainders tree x).1= _ at hrows
  have hpowR : (Trace.concat (primes.map powers)).regular≤primes.length*V := by
    rw [← sum_const_nat primes]
    apply regular_concat_map
    intro p hm
    exact (modulus_run_bounds a cap charge p (hp p hm).1 (hp p hm).2).2.1
  have hpowC : (Trace.concat (primes.map powers)).capacity≤primes.length*V := by
    rw [← sum_const_nat primes]
    apply capacity_concat_map
    intro p hm
    exact (modulus_run_bounds a cap charge p (hp p hm).1 (hp p hm).2).2.2
  have hvalR : (Trace.concat (primes.map scores)).regular≤primes.length*(4*V) := by
    rw [← sum_const_nat primes]
    apply regular_concat_map
    intro p hm
    apply (contribution_run_refines a cap charge p _ (hp p hm).1 (hp p hm).2 _).2.1
    rw [prime_power_exact]
    exact Nat.mod_lt _ (Nat.pow_pos (hp p hm).1)
  have hvalC : (Trace.concat (primes.map scores)).capacity≤primes.length*V := by
    rw [← sum_const_nat primes]
    apply capacity_concat_map
    intro p hm
    apply (contribution_run_refines a cap charge p _ (hp p hm).1 (hp p hm).2 _).2.2
    rw [prime_power_exact]
    exact Nat.mod_lt _ (Nat.pow_pos (hp p hm).1)
  have hR : naturalBits x≤R := by
    change naturalBits x≤(remainderPass tree (x%tree.value)).2+naturalBits x+tree.bits
    omega
  have hV : 1≤V := by
    change 1≤(2*exactDepth (cap+1)+4)*(exactDepth (cap+1)+2)*modulusBitCap a cap
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.succ_pos _)
  have hlen : moduli.length=primes.length := by simp [moduli]
  have hBill : level.directionWork+level.windowWork =
      dir+(levelProducts weights r).2+(buildProducts (exactDepth moduli.length) moduli).2+
        R+primes.length*V+(2^a+1) := by
    unfold level primeLevel
    rw [← hlen]
    change dir+(levelProducts weights r).2+naturalBits x+
      ((buildProducts (exactDepth moduli.length) moduli).2+(R-naturalBits x)+
        moduli.length*V+(2^a+1))=_
    rw [hlen]
    omega
  have hN : primes.length≤primes.length*V := by
    simpa using Nat.mul_le_mul_left primes.length hV
  change (primeLevelTrace weights j r a cap primes).regular≤8*(level.directionWork+level.windowWork) ∧
    (primeLevelTrace weights j r a cap primes).capacity≤2*(level.directionWork+level.windowWork)
  have hseq : primeLevelTrace weights j r a cap primes =
      .words dir thenᵣ source.trace thenᵣ Trace.concat (primes.map powers) thenᵣ bucket.trace thenᵣ
        (batchRemainderRun tree x).trace thenᵣ Trace.concat (primes.map scores) thenᵣ
        .words ((2^a+1)+2*primes.length) := by
    unfold primeLevelTrace
    change .words dir thenᵣ source.trace thenᵣ _ thenᵣ bucket.trace thenᵣ
      (batchRemainderRun bucket.value source.value.value).trace thenᵣ _ thenᵣ _ = _
    rw [ht,hx,hvals,hrows]
    simp only [List.map_map,Function.comp_def,moduli,powers,scores,e,charge]
  simp only [hseq,hBill,Trace.regular,Trace.capacity]
  clear hBill
  change source.trace.regular≤(levelProducts weights r).2 at hsr
  change source.trace.capacity≤(levelProducts weights r).2 at hsc
  change bucket.trace.regular≤(buildProducts (exactDepth moduli.length) moduli).2 at hbr
  change bucket.trace.capacity≤(buildProducts (exactDepth moduli.length) moduli).2 at hbc
  change (batchRemainderRun tree x).trace.regular≤R at hrr
  change (batchRemainderRun tree x).trace.capacity≤2*R at hrc
  rw [show primes.length*(4*V)=4*(primes.length*V) by ring] at hvalR
  exact ⟨regular_prime_combine _ _ _ _ _ _ _ _ _ _ _ _ hsr hpowR hbr hrr hvalR hN,
    capacity_prime_combine _ _ _ _ _ _ _ _ _ _ _ hsc hpowC hbc hrc hvalC⟩



private def primeTrace (weights : List ℤ) (j : ℕ) : Trace :=
  let a := primeWindowDepth weights j
  let cap := chooseByDivision weights.length j
  let sieve := sieveWindow a
  .words (sieve.2+weights.length+j+2+(2*j+5)*(2^a+1)) thenᵣ
    Trace.concat ((scoreLevels j).map fun r => primeLevelTrace weights j r a cap sieve.1)

private theorem prime_trace_bounds (weights : List ℤ) (j : ℕ) (hj : 2*j≤weights.length) :
    let t := primeTrace weights j
    let old := selectPassingPrime weights j
    t.regular≤8*(old.directionWork+old.windowWork) ∧
      t.capacity≤2*(old.directionWork+old.windowWork) := by
  let a := primeWindowDepth weights j
  let cap := chooseByDivision weights.length j
  let sieve := sieveWindow a
  let levels := scoreLevels j
  let stage (r : ℕ) := primeLevel weights j r a cap sieve.1
  let tr (r : ℕ) := primeLevelTrace weights j r a cap sieve.1
  have hK : 0<weights.length.choose j := Nat.choose_pos (by omega)
  have ha : 12≤a := (prime_window_depth_contract weights j hK).1
  have hp (p : ℕ) (hm : p∈sieve.1) : 0<p ∧ p≤2^a := by
    have h := (sieve_window_mem a p ha).mp hm
    simp only [primeWindow,Finset.mem_filter,primesAtMost,Finset.mem_range] at h
    exact ⟨h.1.2.pos,by omega⟩
  have hr := regular_concat_map levels tr
    (fun r => 8*((stage r).directionWork+(stage r).windowWork))
    (fun r _ => (prime_level_trace_bounds weights j r a cap sieve.1 hp).1)
  have hc := capacity_concat_map levels tr
    (fun r => 2*((stage r).directionWork+(stage r).windowWork))
    (fun r _ => (prime_level_trace_bounds weights j r a cap sieve.1 hp).2)
  simp only [List.sum_map_mul_left] at hr hc
  have hsum : (levels.map (fun r => (stage r).directionWork+(stage r).windowWork)).sum =
      (levels.map (fun r => (stage r).directionWork)).sum+
        (levels.map (fun r => (stage r).windowWork)).sum := by
    induction levels with
    | nil => simp
    | cons r rs ih => simp only [List.map_cons,List.sum_cons,ih]; omega
  rw [hsum] at hr hc
  let count := sieve.2+weights.length+j+2+(2*j+5)*(2^a+1)
  simp only [primeTrace,selectPassingPrime,List.map_map,Function.comp_def]
  change ((.words count : Trace) thenᵣ Trace.concat (levels.map tr)).regular≤
    8*((levels.map (fun r => (stage r).directionWork)).sum+weights.length+j+2+
      (sieve.2+(levels.map (fun r => (stage r).windowWork)).sum+(2*j+5)*(2^a+1))) ∧
    ((.words count : Trace) thenᵣ Trace.concat (levels.map tr)).capacity≤_
  simp only [Trace.regular,Trace.capacity]
  change _ ∧ 0+(Trace.concat (levels.map tr)).capacity≤2*((levels.map
    (fun r => (stage r).directionWork)).sum+weights.length+j+2+
      (sieve.2+(levels.map (fun r => (stage r).windowWork)).sum+(2*j+5)*(2^a+1)))
  dsimp only [count]
  omega

private def leftHistogramRun (p : ℕ) (s : BucketSplit) : Run (Array ℕ) :=
  histogramRun (p := p) 0 (fun _ => 0) (fun _ => 0) Prod.fst Prod.fst
    (binaryRecords s.leftOuter).1 (binaryRecords s.leftInner).1

private def rightHistogramRun (p : ℕ) (s : BucketSplit) (j : ℕ) : Run (Array ℕ) :=
  histogramRun (p := p) j (rightRank s.outerPrefix.length) (rightRank s.innerPrefix.length)
    Prod.fst Prod.fst (rightPartialRecords s.outerPrefix s.outerOutside j).1
    (rightPartialRecords s.innerPrefix s.innerOutside j).1

private theorem left_histogram_run_bounds (p : ℕ) (s : BucketSplit) (j : ℕ) :
    let h := (buildBucketHistograms p s j).1
    let r := leftHistogramRun p s
    r.value=h.bins ∧ r.trace.regular≤5*(h.rowVisits+h.digitWork) ∧
      r.trace.capacity≤h.operandBits :=
  histogram_run_refines _ _ _ _ _ _ _

private theorem right_histogram_run_bounds (p : ℕ) (s : BucketSplit) (j : ℕ) :
    let h := (buildBucketHistograms p s j).2
    let r := rightHistogramRun p s j
    r.value=h.bins ∧ r.trace.regular≤5*(h.rowVisits+h.digitWork) ∧
      r.trace.capacity≤h.operandBits :=
  histogram_run_refines _ _ _ _ _ _ _

/-- The split and both generations of each partial list, in natural word
units. The final term pays for the outer dispatch and original mask. -/
private def baseWords (weights : List ℤ) : ℕ :=
  let out := buildDraftSplit weights
  let s := out.1
  let j := layerRadius (prefixLength weights.length)
  out.2+2*((binaryRecords s.bucket.leftOuter).2+(binaryRecords s.bucket.leftInner).2)+
    2*((rightPartialRecords s.outerPrefix s.rightOuterOutside j).2+
      (rightPartialRecords s.innerPrefix s.rightInnerOutside j).2)+12*weights.length+20

/-- Separate the solver's ledger into ordinary work and large-integer
capacity. The prime stage charges its additive source and window volumes
to both accounts. -/
def draftAccounts (weights : List ℤ) (target : ℤ) : ℕ × ℕ :=
  if 17≤weights.length then
    let s := (buildDraftSplit weights).1
    let j := layerRadius (prefixLength weights.length)
    let search := selectPassingPrime s.prefixWeights j
    let p := search.modulus
    letI : NeZero p := ⟨(prime_search_modulus_pos search).ne'⟩
    let cover := greedyHammingCover (p := p) s.prefixWeights j
    let run := runPackedBuckets s.bucket j (finiteResidue target) cover.residues
    let L := run.histograms.1
    let R := run.histograms.2
    let P := search.directionWork+search.windowWork
    ⟨baseWords weights+P+cover.visits+L.rowVisits+R.rowVisits+L.digitWork+R.digitWork+
        run.result.rotationVisits+run.result.left.2+run.result.right.2+(solveDraftExact weights target).2,
      P+cover.operandBits+L.operandBits+R.operandBits⟩
  else
    let rows := binaryRecords weights
    ⟨rows.2+(findDraftRow target rows.1).2+weights.length+5,0⟩

theorem draft_accounts_eq (weights : List ℤ) (target : ℤ) (allowance : ℝ) :
    solveDraftWork weights target allowance=
      (draftAccounts weights target).1+allowance*(draftAccounts weights target).2 := by
  by_cases hn : 17≤weights.length
  · simp only [solveDraftWork,draftAccounts,if_pos hn,baseWords,draftCountedWork,draftBaseCost,
      Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    ring
  · simp [solveDraftWork,draftAccounts,hn]

/-- A mixed-level execution of the solver. High-width operations are replayed
with concrete operands. The split, partial-list generators, rotation, bucket
joins and exact lookup use their counted word blocks. -/
def runDraftRAM (weights : List ℤ) (target : ℤ) : Run (Option ℕ) :=
  if 17≤weights.length then
    let s := (buildDraftSplit weights).1
    let j := layerRadius (prefixLength weights.length)
    let search := selectPassingPrime s.prefixWeights j
    let p := search.modulus
    letI : NeZero p := ⟨(prime_search_modulus_pos search).ne'⟩
    let cover := greedyHammingCover (p := p) s.prefixWeights j
    let run := runPackedBuckets s.bucket j (finiteResidue target) cover.residues
    let answer := exactJoin leftExactKey rightExactKey (decodeExactPair s) (decodeExactCharge s)
      target run.result.left.1 run.result.right.1
    ⟨answer.1.map (packExactWitness s),
      .words (baseWords weights) thenᵣ primeTrace s.prefixWeights j thenᵣ
        coverTrace (p := p) s.prefixWeights j thenᵣ (leftHistogramRun p s.bucket).trace thenᵣ
        (rightHistogramRun p s.bucket j).trace thenᵣ
        .words (run.result.rotationVisits+run.result.left.2+run.result.right.2+answer.2)⟩
  else
    let rows := binaryRecords weights
    let result := findDraftRow target rows.1
    ⟨result.1.map Prod.snd,.words (rows.2+result.2+weights.length+5)⟩

theorem run_draft_ram_value (weights : List ℤ) (target : ℤ) :
    (runDraftRAM weights target).value=solveDraft weights target := by
  by_cases hn : 17≤weights.length
  · simp only [runDraftRAM,solveDraft,if_pos hn,solveDraftExact,solveAutoExact,solveGreedyExact,
      solvePackedExact]
  · simp only [runDraftRAM,solveDraft,if_neg hn]

theorem run_draft_ram_charges (weights : List ℤ) (target : ℤ) :
    let trace := (runDraftRAM weights target).trace
    let account := draftAccounts weights target
    trace.regular≤8*account.1 ∧ trace.capacity≤2*account.2 := by
  by_cases hn : 17≤weights.length
  · let n := weights.length
    let s := (buildDraftSplit weights).1
    let j := layerRadius (prefixLength n)
    let search := selectPassingPrime s.prefixWeights j
    let p := search.modulus
    letI : NeZero p := ⟨(prime_search_modulus_pos search).ne'⟩
    let cover := greedyHammingCover (p := p) s.prefixWeights j
    let run := runPackedBuckets s.bucket j (finiteResidue target) cover.residues
    let finalWords := run.result.rotationVisits+run.result.left.2+run.result.right.2+
      (solveDraftExact weights target).2
    have hprefix : s.prefixWeights.length=prefixLength n := by
      simpa [ExactSplit.prefixWeights] using (build_draft_split_contract weights).2.1
    have hj : 2*j≤s.prefixWeights.length := by rw [hprefix]; unfold j layerRadius; omega
    obtain ⟨hpr,hpc⟩ := prime_trace_bounds s.prefixWeights j hj
    obtain ⟨hcr,hcc⟩ := cover_trace_bounds (p := p) s.prefixWeights j
    obtain ⟨_,hlr,hlc⟩ := left_histogram_run_bounds p s.bucket j
    obtain ⟨_,hrr,hrc⟩ := right_histogram_run_bounds p s.bucket j
    simp only [runDraftRAM,draftAccounts,if_pos hn,Trace.regular,Trace.capacity]
    change baseWords weights+((primeTrace s.prefixWeights j).regular+
      ((coverTrace s.prefixWeights j (p := p)).regular+((leftHistogramRun p s.bucket).trace.regular+
        ((rightHistogramRun p s.bucket j).trace.regular+finalWords))))≤
      8*(baseWords weights+(search.directionWork+search.windowWork)+cover.visits+
        run.histograms.1.rowVisits+run.histograms.2.rowVisits+
        run.histograms.1.digitWork+run.histograms.2.digitWork+
        run.result.rotationVisits+run.result.left.2+run.result.right.2+
        (solveDraftExact weights target).2) ∧ _
    change (primeTrace s.prefixWeights j).regular≤8*(search.directionWork+search.windowWork) at hpr
    change (primeTrace s.prefixWeights j).capacity≤2*(search.directionWork+search.windowWork) at hpc
    change (coverTrace s.prefixWeights j (p := p)).regular≤5*cover.visits at hcr
    change (coverTrace s.prefixWeights j (p := p)).capacity≤cover.operandBits at hcc
    change (leftHistogramRun p s.bucket).trace.regular≤
      5*(run.histograms.1.rowVisits+run.histograms.1.digitWork) at hlr
    change (leftHistogramRun p s.bucket).trace.capacity≤run.histograms.1.operandBits at hlc
    change (rightHistogramRun p s.bucket j).trace.regular≤
      5*(run.histograms.2.rowVisits+run.histograms.2.digitWork) at hrr
    change (rightHistogramRun p s.bucket j).trace.capacity≤run.histograms.2.operandBits at hrc
    refine ⟨?_,?_⟩
    · dsimp only [finalWords]
      omega
    · change 0+((primeTrace s.prefixWeights j).capacity+
        ((coverTrace s.prefixWeights j (p := p)).capacity+((leftHistogramRun p s.bucket).trace.capacity+
          ((rightHistogramRun p s.bucket j).trace.capacity+0))))≤
          2*(search.directionWork+search.windowWork+cover.operandBits+
            run.histograms.1.operandBits+run.histograms.2.operandBits)
      omega
  · simp only [runDraftRAM,draftAccounts,if_neg hn,Trace.regular,Trace.capacity]
    omega

/-- The counted ledger dominates mixed-level RAM work. The factor eight
pays for the control and packing replay, and the word tariff pays for
operations on addresses, masks, and ordinary keys. -/
theorem run_draft_ram_cost (weights : List ℤ) (target : ℤ) (r : Tariff) (a : ℕ)
    (hw : 1≤r.wordCost)
    (fast : r.FastThrough (2*(draftAccounts weights target).2) a) :
    ((runDraftRAM weights target).trace.cost r:ℝ)≤
      (8*(r.wordCost:ℝ))*solveDraftWork weights target a := by
  let t := (runDraftRAM weights target).trace
  let account := draftAccounts weights target
  obtain ⟨hr,hb⟩ := run_draft_ram_charges weights target
  have htime := trace_cost_le r a _ hw fast t hb
  have hword := Nat.mul_le_mul_left r.wordCost hr
  have hmulti := Nat.mul_le_mul_left a hb
  have hm : a*(2*account.2)≤(8*r.wordCost)*(a*account.2) := by
    have hrate : 2≤8*r.wordCost := by omega
    calc
      _ = 2*(a*account.2) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hrate
  have h : t.cost r≤(8*r.wordCost)*(account.1+a*account.2) := calc
    _ ≤ r.wordCost*(8*account.1)+a*(2*account.2) := htime.trans (Nat.add_le_add hword hmulti)
    _ ≤ _ := by rw [Nat.mul_add,show r.wordCost*(8*account.1)=8*r.wordCost*account.1 by ring]; omega
  rw [draft_accounts_eq]
  exact_mod_cast h

/-- Conditional bit-cost envelope for the mixed-level execution. Supplying
a polynomial word tariff and finite fast-arithmetic allowance specializes it
to the same asymptotic exponent. -/
theorem run_draft_ram_exponential (weights : List ℤ) (target : ℤ)
    (distinct : Distinct (fun i : Fin weights.length => weights[i])) (r : Tariff) (a : ℕ)
    (hw : 1≤r.wordCost)
    (fast : r.FastThrough (2*(draftAccounts weights target).2) a) :
    ((runDraftRAM weights target).trace.cost r:ℝ)≤
      (8*(r.wordCost:ℝ))*
      ((6144*draftOverheadPolynomial weights.length (primeMagnitudeBits weights) a*
        ((weights.length:ℝ)+1)^2+12*(weights.length:ℝ)+262185)*
          (2:ℝ)^((432838/1000000:ℝ)*weights.length)) := by
  refine (run_draft_ram_cost weights target r a hw fast).trans ?_
  exact mul_le_mul_of_nonneg_left (solve_draft_counted_exponential weights target distinct a (by positivity))
    (by positivity)

/-- Twice the capacity account is already bounded by the previous
polynomial-times-exponential ledger at unit allowance. This bounds each
arithmetic request by a singly exponential function with polynomial prefactor. -/
theorem draft_capacity_exponential (weights : List ℤ) (target : ℤ)
    (distinct : Distinct (fun i : Fin weights.length => weights[i])) :
    (2:ℝ)*(draftAccounts weights target).2≤
      2*((6144*draftOverheadPolynomial weights.length (primeMagnitudeBits weights) 1*
        ((weights.length:ℝ)+1)^2+12*(weights.length:ℝ)+262185)*
          (2:ℝ)^((432838/1000000:ℝ)*weights.length)) := by
  have h := solve_draft_counted_exponential weights target distinct 1 (by norm_num)
  have he := draft_accounts_eq weights target (1:ℝ)
  rw [he,one_mul] at h
  have h₀ : (0:ℝ)≤(draftAccounts weights target).1 := Nat.cast_nonneg _
  linarith only [h,h₀]


end BitRAM


end Executable

end

end DistinctSums
