import Mathlib.Computability.TuringMachine.Computable

/-! Fixed-stack resource facts for Mathlib's TM2 model. Although FinTM2
allows arbitrary types on internal stacks, a fixed machine can write
only finitely many values there. -/

namespace AlteaLeanBridge

open Turing

set_option linter.style.haveILetI false

section Stock

variable {K : Type} {Γ : K → Type} {L σ : Type}

/-- Each PUSH can write only the image of its finite state set. -/
private noncomputable def writes [Fintype σ] (q : TM2.Stmt Γ L σ) : Finset (Σ j, Γ j) :=
  letI : DecidableEq (Σ j, Γ j) := Classical.decEq _
  match q with
  | .push j f rest => Finset.univ.image (fun s => ⟨j,f s⟩) ∪ writes rest
  | .peek _ _ rest | .pop _ _ rest | .load _ rest => writes rest
  | .branch _ lo hi => writes lo ∪ writes hi
  | .goto _ | .halt => ∅

private def supported (inventory : Finset (Σ j, Γ j)) (stack : ∀ j, List (Γ j)) : Prop :=
  ∀ j x, x∈stack j → (⟨j,x⟩ : Σ j,Γ j)∈inventory

private theorem line_preserves_stock [DecidableEq K] [Fintype σ]
    (inventory : Finset (Σ j,Γ j)) (q : TM2.Stmt Γ L σ) (hq : writes q⊆inventory)
    (v : σ) (s : ∀ j, List (Γ j)) (hs : supported inventory s) :
    supported inventory (TM2.stepAux q v s).stk := by
  classical
  letI : DecidableEq (Σ j,Γ j) := Classical.decEq _
  induction q generalizing v s with
  | push j f next ih =>
    unfold writes at hq
    simp only [TM2.stepAux]
    apply ih (Finset.subset_union_right.trans hq)
    intro k x hx
    by_cases h : k=j
    · subst k
      simp only [Function.update_self,List.mem_cons] at hx
      rcases hx with rfl|hx
      · exact hq (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩))
      · exact hs j x hx
    · rw [Function.update_of_ne h] at hx
      exact hs k x hx
  | peek j f next ih =>
    exact ih hq (f v (s j).head?) s hs
  | pop j f next ih =>
    simp only [TM2.stepAux]
    apply ih hq
    intro k x hx
    by_cases h : k=j
    · subst k
      rw [Function.update_self] at hx
      exact hs j x (List.mem_of_mem_tail hx)
    · rw [Function.update_of_ne h] at hx
      exact hs k x hx
  | load f next ih => exact ih hq (f v) s hs
  | branch f yes no ihyes ihno =>
    unfold writes at hq
    simp only [TM2.stepAux]
    cases h : f v with
    | false =>
      exact ihno (Finset.subset_union_right.trans hq) v s hs
    | true =>
      exact ihyes (Finset.subset_union_left.trans hq) v s hs
  | goto f => exact hs
  | halt => exact hs

/-- The finite set includes every input symbol and every symbol written
by any label on any finite control state. -/
noncomputable def inventory (m : FinTM2) : Finset (Σ j, m.Γ j) := by
  classical
  letI : DecidableEq (Σ j,m.Γ j) := Classical.decEq _
  letI : Fintype m.Λ := m.ΛFin
  letI : Fintype m.σ := m.σFin
  letI : Fintype (m.Γ m.k₀) := m.Γk₀Fin
  exact (Finset.univ.image (fun x : m.Γ m.k₀ => (⟨m.k₀,x⟩ : Σ j,m.Γ j))) ∪
    (Finset.univ.biUnion (fun label => writes (m.m label)))

/-- Every input and every reachable configuration can be encoded over
a fixed finite alphabet, including the internal stacks. -/
def FiniteSymbols (m : FinTM2) (c : m.Cfg) : Prop := supported (inventory m) c.stk

theorem init_finite_symbols (m : FinTM2) (input : List (m.Γ m.k₀)) :
    FiniteSymbols m (initList m input) := by
  classical
  letI : Fintype (m.Γ m.k₀) := m.Γk₀Fin
  letI : DecidableEq (Σ j,m.Γ j) := Classical.decEq _
  intro j x hx
  by_cases hj : j=m.k₀
  · subst j
    unfold inventory
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)
  · simp [initList,hj] at hx

theorem step_finite_symbols (m : FinTM2) (c next : m.Cfg)
    (hc : FiniteSymbols m c) (hstep : m.step c=some next) : FiniteSymbols m next := by
  classical
  letI : Fintype m.Λ := m.ΛFin
  letI : Fintype m.σ := m.σFin
  letI : DecidableEq (Σ j,m.Γ j) := Classical.decEq _
  cases c with
  | mk label v s =>
    cases label with
    | none => simp at hstep
    | some q =>
      change some (TM2.stepAux (m.m q) v s)=some next at hstep
      cases hstep
      apply line_preserves_stock (inventory m) (m.m q) _ v s hc
      intro z hz
      unfold inventory
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q,Finset.mem_univ _,hz⟩)

end Stock

/-- The number of interpreted commands in a source line, allowing for the
larger of the two conditional continuations. -/
def lineBound {K : Type} {Γ : K → Type} {L σ : Type} : TM2.Stmt Γ L σ → ℕ
  | .push _ _ q | .peek _ _ q | .pop _ _ q | .load _ q => lineBound q+1
  | .branch _ lo hi => max (lineBound lo) (lineBound hi)+1
  | .goto _ | .halt => 1

private def lineRun {K : Type} [DecidableEq K] {Γ : K → Type} {L σ : Type} :
    TM2.Stmt Γ L σ → σ → (∀ k, List (Γ k)) → TM2.Cfg Γ L σ × ℕ
  | .push k f q, v, s => let rest := lineRun q v (Function.update s k (f v::s k))
                         (rest.1,rest.2+1)
  | .peek k f q, v, s => let rest := lineRun q (f v (s k).head?) s
                         (rest.1,rest.2+1)
  | .pop k f q, v, s => let rest := lineRun q (f v (s k).head?) (Function.update s k (s k).tail)
                        (rest.1,rest.2+1)
  | .load f q, v, s => let rest := lineRun q (f v) s
                       (rest.1,rest.2+1)
  | .branch f lo hi, v, s =>
    let rest := if f v then lineRun lo v s else lineRun hi v s
    (rest.1,rest.2+1)
  | .goto f, v, s => (⟨some (f v),v,s⟩,1)
  | .halt, v, s => (⟨none,v,s⟩,1)

private theorem line_run_spec {K : Type} [DecidableEq K] {Γ : K → Type} {L σ : Type}
    (q : TM2.Stmt Γ L σ) (v : σ) (s : ∀ k, List (Γ k)) :
    (lineRun q v s).1=TM2.stepAux q v s ∧ (lineRun q v s).2≤lineBound q := by
  induction q generalizing v s with
  | push k f q ih =>
    obtain ⟨he,hl⟩ := ih v (Function.update s k (f v::s k))
    exact ⟨he,Nat.succ_le_succ hl⟩
  | peek k f q ih =>
    obtain ⟨he,hl⟩ := ih (f v (s k).head?) s
    exact ⟨he,Nat.succ_le_succ hl⟩
  | pop k f q ih =>
    obtain ⟨he,hl⟩ := ih (f v (s k).head?) (Function.update s k (s k).tail)
    exact ⟨he,Nat.succ_le_succ hl⟩
  | load f q ih =>
    obtain ⟨he,hl⟩ := ih (f v) s
    exact ⟨he,Nat.succ_le_succ hl⟩
  | branch f lo hi hlo hhi =>
    obtain ⟨he,hl⟩ := hlo v s
    obtain ⟨hf,hh⟩ := hhi v s
    cases hz : f v
    · simpa [lineRun,TM2.stepAux,hz,lineBound,hf] using
        hh.trans (le_max_right (lineBound lo) (lineBound hi))
    · simpa [lineRun,TM2.stepAux,hz,lineBound,he] using
        hl.trans (le_max_left (lineBound lo) (lineBound hi))
  | goto f => exact ⟨rfl,le_rfl⟩
  | halt => exact ⟨rfl,le_rfl⟩

/-- A uniform constant bounds the number of stack and finite-control
commands in a machine transition. -/
noncomputable def commandBudget (m : FinTM2) : ℕ :=
  letI : Fintype m.Λ := m.ΛFin
  Finset.univ.sup (fun label : m.Λ => lineBound (m.m label))

/-- The interpreter for one line preserves the transition result and fits
the fixed command budget. -/
theorem transition_commands (m : FinTM2) (c next : m.Cfg) (h : m.step c=some next) :
    ∃ k≤commandBudget m,
      match c.l with
      | none => False
      | some label => lineRun (m.m label) c.var c.stk=(next,k) := by
  classical
  letI : Fintype m.Λ := m.ΛFin
  cases c with
  | mk label v s =>
    cases label with
    | none => simp at h
    | some label =>
      change some (TM2.stepAux (m.m label) v s)=some next at h
      cases h
      obtain ⟨he,hk⟩ := line_run_spec (m.m label) v s
      refine ⟨(lineRun (m.m label) v s).2,
        hk.trans (Finset.le_sup (f := fun x : m.Λ => lineBound (m.m x)) (Finset.mem_univ label)),?_⟩
      exact Prod.ext he rfl

/-- One source line can add at most one cell per command to each stack. -/
private theorem line_depth {K : Type} [DecidableEq K] {Γ : K → Type} {L σ : Type}
    (q : TM2.Stmt Γ L σ) (v : σ) (s : ∀ k, List (Γ k)) (j : K) :
    ((TM2.stepAux q v s).stk j).length≤(s j).length+lineBound q := by
  induction q generalizing v s with
  | push k f q ih =>
    simp only [TM2.stepAux,lineBound]
    refine (ih v (Function.update s k (f v::s k))).trans ?_
    by_cases h : j=k
    · subst j
      simp only [Function.update_self,List.length_cons]
      omega
    · rw [Function.update_of_ne h]
      omega
  | peek k f q ih =>
    exact (ih (f v (s k).head?) s).trans (by simp [lineBound])
  | pop k f q ih =>
    simp only [TM2.stepAux,lineBound]
    refine (ih (f v (s k).head?) (Function.update s k (s k).tail)).trans ?_
    by_cases h : j=k
    · subst j
      rw [Function.update_self]
      rw [List.length_tail]
      omega
    · rw [Function.update_of_ne h]
      omega
  | load f q ih => exact (ih (f v) s).trans (by simp [lineBound])
  | branch f lo hi hlo hhi =>
    simp only [TM2.stepAux,lineBound]
    cases h : f v
    · change ((TM2.stepAux hi v s).stk j).length≤_
      exact (hhi v s).trans (by have := le_max_right (lineBound lo) (lineBound hi); omega)
    · change ((TM2.stepAux lo v s).stk j).length≤_
      exact (hlo v s).trans (by have := le_max_left (lineBound lo) (lineBound hi); omega)
  | goto f => simp [TM2.stepAux,lineBound]
  | halt => simp [TM2.stepAux,lineBound]

theorem transition_depth (m : FinTM2) (c next : m.Cfg) (h : m.step c=some next)
    (j : m.K) : (next.stk j).length≤(c.stk j).length+commandBudget m := by
  letI : Fintype m.Λ := m.ΛFin
  cases c with
  | mk label v s =>
    cases label with
    | none => simp at h
    | some label =>
      change some (TM2.stepAux (m.m label) v s)=some next at h
      cases h
      exact (line_depth (m.m label) v s j).trans
        (Nat.add_le_add_left (Finset.le_sup (f := fun x : m.Λ => lineBound (m.m x))
          (Finset.mem_univ label)) _)

/-- The largest index on each stack is bounded by input length plus a
fixed number of cells per step, irrespective of the internal alphabet. -/
theorem tape_depth (m : FinTM2) (input : List (m.Γ m.k₀)) (n : ℕ) (c : m.Cfg)
    (h : (fun s => Option.bind s m.step)^[n] (some (initList m input))=some c)
    (j : m.K) : (c.stk j).length ≤ input.length+n*commandBudget m := by
  induction n generalizing c with
  | zero =>
    simp only [Function.iterate_zero,id_eq,Option.some.injEq] at h
    subst c
    by_cases hj : j=m.k₀
    · subst j
      simp [initList]
    · simp [initList,hj]
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h
    change Option.bind ((fun s => Option.bind s m.step)^[n] (some (initList m input)))
      m.step=some c at h
    cases hp : (fun s => Option.bind s m.step)^[n] (some (initList m input)) with
    | none =>
      rw [hp] at h
      cases h
    | some p =>
      rw [hp] at h
      have hs : m.step p=some c := h
      have h₁ := transition_depth m p c hs j
      have h₂ := ih p hp
      rw [Nat.succ_mul]
      omega

end AlteaLeanBridge
