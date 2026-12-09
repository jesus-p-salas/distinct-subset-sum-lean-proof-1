import WordStack

/-! The memory view of a fixed machine. Popping changes a pointer, so the
old cell can remain in the word store. A line starts with an arbitrary
representation of its live stacks, including stale cells above a pointer. -/

namespace AlteaLeanBridge

open Turing

structure StackCells (α : Type) where
  depth : ℕ
  cells : ℕ → Option α

namespace StackCells

variable {α : Type}

def empty : StackCells α := ⟨0, fun _ => none⟩

def push (s : StackCells α) (x : α) : StackCells α :=
  ⟨s.depth+1, Function.update s.cells s.depth (some x)⟩

def peek (s : StackCells α) : Option α :=
  if s.depth=0 then none else s.cells (s.depth-1)

def pop (s : StackCells α) : StackCells α := ⟨s.depth-1,s.cells⟩

private def agrees (cells : ℕ → Option α) : ℕ → List α → Prop
  | 0, [] => True
  | n+1, x::xs => cells n=some x ∧ agrees cells n xs
  | _, _ => False

def Represents (s : StackCells α) (xs : List α) : Prop := agrees s.cells s.depth xs

theorem represented_depth {s : StackCells α} {xs : List α} (h : s.Represents xs) :
    s.depth=xs.length := by
  rcases s with ⟨n,cells⟩
  induction n generalizing xs with
  | zero => cases xs <;> simp_all [Represents,agrees]
  | succ n ih =>
    cases xs with
    | nil => exact h.elim
    | cons x xs => exact congrArg Nat.succ (ih h.2)

private theorem agrees_update (cells : ℕ → Option α) (n pos : ℕ) (v : Option α)
    (h : n≤pos) (xs : List α) :
    agrees (Function.update cells pos v) n xs ↔ agrees cells n xs := by
  induction n generalizing xs with
  | zero => cases xs <;> rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      change (_ = some x ∧ _) ↔ (_ = some x ∧ _)
      rw [Function.update_of_ne (by omega : n≠pos), ih (by omega)]

theorem represents_empty : (empty : StackCells α).Represents [] := trivial

theorem represents_push {s : StackCells α} {xs : List α} (h : s.Represents xs) (x : α) :
    (s.push x).Represents (x::xs) := by
  change Function.update s.cells s.depth (some x) s.depth=some x ∧
    agrees (Function.update s.cells s.depth (some x)) s.depth xs
  rw [Function.update_self, agrees_update s.cells _ _ _ le_rfl]
  exact ⟨rfl,h⟩

theorem represents_peek {s : StackCells α} {xs : List α} (h : s.Represents xs) :
    s.peek=xs.head? := by
  rcases s with ⟨n,cells⟩
  cases n <;> cases xs <;> simp_all [Represents, agrees, peek]

theorem represents_pop {s : StackCells α} {xs : List α} (h : s.Represents xs) :
    s.pop.Represents xs.tail := by
  rcases s with ⟨n,cells⟩
  cases n <;> cases xs <;> simp_all [Represents, agrees, pop]

/-- Read a bounded interval in top-to-bottom order. The returned count is
the number of visited cells. -/
private def readCells (cells : ℕ → Option α) : ℕ → List α × ℕ
  | 0 => ([],0)
  | n+1 =>
    let rest := readCells cells n
    (match cells n with | some x => x::rest.1 | none => rest.1,rest.2+1)

def read (s : StackCells α) : List α × ℕ := readCells s.cells s.depth

theorem read_exact {s : StackCells α} {xs : List α} (h : s.Represents xs) :
    s.read=(xs,xs.length) := by
  rcases s with ⟨n,cells⟩
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons x xs => exact h.elim
  | succ n ih =>
    cases xs with
    | nil => exact h.elim
    | cons x xs =>
      change cells n=some x ∧ agrees cells n xs at h
      have he : readCells cells n=(xs,xs.length) := ih h.2
      simp [read,readCells,h.1,he]

/-- Load the last symbol first so that the first symbol is at the top. -/
def write : List α → StackCells α × ℕ
  | [] => (empty,0)
  | x::xs => let rest := write xs; (rest.1.push x,rest.2+1)

theorem write_exact (xs : List α) :
    (write xs).1.Represents xs ∧ (write xs).2=xs.length := by
  induction xs with
  | nil => exact ⟨represents_empty,rfl⟩
  | cons x xs ih => exact ⟨represents_push ih.1 x,congrArg Nat.succ ih.2⟩

end StackCells

section Machine

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

structure IndexedCfg (Γ : K → Type) (Λ σ : Type) where
  label : Option Λ
  control : σ
  bank : ∀ j, StackCells (Γ j)

def IndexedCfg.Represents (c : IndexedCfg Γ Λ σ) (ref : TM2.Cfg Γ Λ σ) : Prop :=
  c.label=ref.l ∧ c.control=ref.var ∧ ∀ j, (c.bank j).Represents (ref.stk j)

theorem update_represents {stks : ∀ j, StackCells (Γ j)} {ref : ∀ j, List (Γ j)}
    (h : ∀ j, (stks j).Represents (ref j)) (k : K)
    {s : StackCells (Γ k)} {xs : List (Γ k)} (hk : s.Represents xs) :
    ∀ j, (Function.update stks k s j).Represents (Function.update ref k xs j) := by
  intro j
  by_cases he : j=k
  · subst j
    simpa only [Function.update_self] using hk
  · simpa only [Function.update_of_ne he] using h j

/-- Replay a source line on addressed cells. Its counter counts dispatched
commands. The finite callbacks are fixed for the chosen machine. -/
def replayLine :
    TM2.Stmt Γ Λ σ → σ → (∀ k, StackCells (Γ k)) → IndexedCfg Γ Λ σ × ℕ
  | .push k f next, v, bank =>
    let rest := replayLine next v (Function.update bank k ((bank k).push (f v)))
    (rest.1,rest.2+1)
  | .peek k f next, v, bank =>
    let rest := replayLine next (f v (bank k).peek) bank
    (rest.1,rest.2+1)
  | .pop k f next, v, bank =>
    let rest := replayLine next (f v (bank k).peek)
      (Function.update bank k (bank k).pop)
    (rest.1,rest.2+1)
  | .load f next, v, bank =>
    let rest := replayLine next (f v) bank
    (rest.1,rest.2+1)
  | .branch f yes no, v, bank =>
    let rest := if f v then replayLine yes v bank else replayLine no v bank
    (rest.1,rest.2+1)
  | .goto f, v, bank => (⟨some (f v),v,bank⟩,1)
  | .halt, v, bank => (⟨none,v,bank⟩,1)

theorem replay_line_exact (q : TM2.Stmt Γ Λ σ) (v : σ)
    (bank : ∀ k, StackCells (Γ k)) (ref : ∀ k, List (Γ k))
    (h : ∀ j, (bank j).Represents (ref j)) :
    let result := replayLine q v bank
    result.1.Represents (TM2.stepAux q v ref) ∧ result.2≤lineBound q := by
  induction q generalizing v bank ref with
  | push k f next ih =>
    obtain ⟨he,hc⟩ := ih v _ _ (update_represents h k (StackCells.represents_push (h k) (f v)))
    exact ⟨he,Nat.succ_le_succ hc⟩
  | peek k f next ih =>
    obtain ⟨he,hc⟩ := ih (f v (ref k).head?) bank ref h
    simpa only [replayLine,StackCells.represents_peek (h k),TM2.stepAux,lineBound,
      Nat.add_le_add_iff_right] using And.intro he hc
  | pop k f next ih =>
    obtain ⟨he,hc⟩ := ih (f v (ref k).head?) _ _ (update_represents h k (StackCells.represents_pop (h k)))
    simpa only [replayLine,StackCells.represents_peek (h k),TM2.stepAux,lineBound,
      Nat.add_le_add_iff_right] using And.intro he hc
  | load f next ih =>
    obtain ⟨he,hc⟩ := ih (f v) bank ref h
    exact ⟨he,Nat.succ_le_succ hc⟩
  | branch f yes no ihY ihN =>
    obtain ⟨hy,hcy⟩ := ihY v bank ref h
    obtain ⟨hn,hcn⟩ := ihN v bank ref h
    cases hz : f v
    · simpa only [TM2.stepAux,replayLine,hz,Bool.false_eq_true,ite_false,
        Bool.cond_false,lineBound,Nat.add_le_add_iff_right] using
        And.intro hn (hcn.trans (le_max_right (lineBound yes) (lineBound no)))
    · simpa only [TM2.stepAux,replayLine,hz,ite_true,Bool.cond_true,lineBound,
        Nat.add_le_add_iff_right] using
        And.intro hy (hcy.trans (le_max_left (lineBound yes) (lineBound no)))
  | goto f => exact ⟨⟨rfl,rfl,h⟩,le_rfl⟩
  | halt => exact ⟨⟨rfl,rfl,h⟩,le_rfl⟩

/-- The available stack region must also hold the intermediate pointers
inside each source line. Each push needs room for the next free pointer. -/
def LineFits (cap : K → ℕ) : TM2.Stmt Γ Λ σ → σ →
    (∀ j, StackCells (Γ j)) → Prop
  | .push k f next, v, bank =>
    (bank k).depth+1<cap k ∧
      LineFits cap next v (Function.update bank k ((bank k).push (f v)))
  | .peek k f next, v, bank => LineFits cap next (f v (bank k).peek) bank
  | .pop k f next, v, bank =>
    LineFits cap next (f v (bank k).peek) (Function.update bank k (bank k).pop)
  | .load f next, v, bank => LineFits cap next (f v) bank
  | .branch f yes no, v, bank =>
    if f v then LineFits cap yes v bank else LineFits cap no v bank
  | .goto _, _, _ | .halt, _, _ => True

theorem line_fits (cap : K → ℕ) (q : TM2.Stmt Γ Λ σ) (v : σ)
    (bank : ∀ j, StackCells (Γ j)) (room : ∀ j, (bank j).depth+lineBound q<cap j) :
    LineFits cap q v bank := by
  induction q generalizing v bank with
  | push k f next ih =>
    refine ⟨?_,ih v _ ?_⟩
    · have h := room k
      simp only [lineBound] at h
      omega
    · intro j
      have h := room j
      simp only [lineBound] at h
      by_cases hj : j=k
      · subst j
        rw [Function.update_self]
        change (bank k).depth+1+lineBound next<cap k
        omega
      · rw [Function.update_of_ne hj]
        omega
  | peek k f next ih =>
    apply ih
    intro j
    have h := room j
    simp only [lineBound] at h
    omega
  | pop k f next ih =>
    apply ih
    intro j
    have h := room j
    simp only [lineBound] at h
    by_cases hj : j=k
    · subst j
      rw [Function.update_self]
      change (bank k).depth-1+lineBound next<cap k
      omega
    · rw [Function.update_of_ne hj]
      omega
  | load f next ih =>
    apply ih
    intro j
    have h := room j
    simp only [lineBound] at h
    omega
  | branch f yes no ihY ihN =>
    cases h : f v
    · simpa only [LineFits,h,Bool.false_eq_true,ite_false] using
        ihN v bank (fun j => (Nat.add_le_add_left
          (le_max_right (lineBound yes) (lineBound no)) (bank j).depth).trans_lt
          (by have h := room j; simp only [lineBound] at h; omega))
    · simpa only [LineFits,h,ite_true] using
        ihY v bank (fun j => (Nat.add_le_add_left
          (le_max_left (lineBound yes) (lineBound no)) (bank j).depth).trans_lt
          (by have h := room j; simp only [lineBound] at h; omega))
  | goto _ => trivial
  | halt => trivial

end Machine

open DistinctSums.Executable.BitRAM.Arithmetic

/-- Reserve one source line of extra pointer space beyond the state at
transition boundaries. The extra space uses only a fixed address factor. -/
theorem reachable_line_fits (m : FinTM2) (input : List (m.Γ m.k₀))
    (b C t : ℕ) (hb : 0<b) (hin : input.length≤2*b)
    (ht : t≤C*((input.length+1)*bits input.length))
    (ref : m.Cfg) (cfg : IndexedCfg m.Γ m.Λ m.σ) (hcfg : cfg.Represents ref)
    (hrun : (fun s => Option.bind s m.step)^[t] (some (initList m input))=some ref)
    (l : m.Λ) :
    LineFits (fun _ => 2^(2*bits b+bits (2+6*(C+1)*commandBudget m)))
      (m.m l) cfg.control cfg.bank := by
  let _ : Fintype m.Λ := m.ΛFin
  have hl : lineBound (m.m l)≤commandBudget m :=
    Finset.le_sup (f := fun x : m.Λ => lineBound (m.m x)) (Finset.mem_univ l)
  have hmul : 1≤(input.length+1)*bits input.length := by
    exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have ht' : t+1≤(C+1)*((input.length+1)*bits input.length) := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add ht hmul
  apply line_fits
  intro j
  rw [StackCells.represented_depth (hcfg.2.2 j)]
  exact (Nat.add_le_add_left hl _).trans_lt
    (by simpa using stack_addresses_fit_with_slack m input b (C+1) t 1 hb hin ht' ref hrun j)

/-- Load the input stack and initialize the remaining pointers. The count
is the number of input symbols moved. -/
def loadInput (m : FinTM2) (input : List (m.Γ m.k₀)) :
    IndexedCfg m.Γ m.Λ m.σ × ℕ :=
  let loaded := StackCells.write input
  (⟨some m.main,m.initialState,Function.update (fun _ => StackCells.empty) m.k₀ loaded.1⟩,
    loaded.2)

theorem load_input_exact (m : FinTM2) (input : List (m.Γ m.k₀)) :
    (loadInput m input).1.Represents (initList m input) ∧
      (loadInput m input).2=input.length := by
  obtain ⟨hbank,hc⟩ := StackCells.write_exact input
  refine ⟨⟨rfl,rfl,?_⟩,hc⟩
  intro j
  by_cases hj : j=m.k₀
  · subst j
    simpa [loadInput,initList] using hbank
  · simpa [loadInput,initList,hj] using
      (StackCells.represents_empty (α := m.Γ j))

/-- A fuel-limited driver. Fuel is a proved upper bound and is tested in
constant word work per transition. Dispatch and each executed source
command contribute one to the returned count. -/
def replay (m : FinTM2) : ℕ → IndexedCfg m.Γ m.Λ m.σ → IndexedCfg m.Γ m.Λ m.σ × ℕ
  | 0, cfg => (cfg,0)
  | fuel+1, cfg =>
    match cfg.label with
    | none => (cfg,0)
    | some l =>
      let line := replayLine (m.m l) cfg.control cfg.bank
      let rest := replay m fuel line.1
      (rest.1,rest.2+(line.2+1))

theorem replay_exact (m : FinTM2) (n fuel : ℕ) (hf : n≤fuel)
    (ref finish : m.Cfg) (cfg : IndexedCfg m.Γ m.Λ m.σ) (hcfg : cfg.Represents ref)
    (h : (fun s => Option.bind s m.step)^[n] (some ref)=some finish)
    (hstop : finish.l=none) :
    let result := replay m fuel cfg
    result.1.Represents finish ∧ result.2≤n*(commandBudget m+1) := by
  let _ : Fintype m.Λ := m.ΛFin
  induction n generalizing fuel ref cfg with
  | zero =>
    simp only [Function.iterate_zero,id_eq,Option.some.injEq] at h
    subst ref
    have hl : cfg.label=none := hcfg.1.trans hstop
    cases fuel <;> simpa [replay,hl] using hcfg
  | succ n ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rcases ref with ⟨l,v,s⟩
      rcases hcfg with ⟨hl,hv,hbank⟩
      rw [Function.iterate_succ_apply] at h
      change (fun z => Option.bind z m.step)^[n] (m.step ⟨l,v,s⟩)=some finish at h
      cases l with
      | none =>
        change (fun z => Option.bind z m.step)^[n] none=some finish at h
        rw [Function.iterate_fixed (f := fun z => Option.bind z m.step) (x := none) (by rfl)] at h
        cases h
      | some l =>
        change cfg.label=some l at hl
        change cfg.control=v at hv
        change ∀ j, (cfg.bank j).Represents (s j) at hbank
        obtain ⟨hline,hcount⟩ := replay_line_exact (m.m l) v cfg.bank s hbank
        obtain ⟨he,hc⟩ := ih fuel (Nat.le_of_succ_le_succ hf) _ _ hline h
        have hlB : lineBound (m.m l)≤commandBudget m :=
          Finset.le_sup (f := fun x : m.Λ => lineBound (m.m x)) (Finset.mem_univ l)
        refine ⟨?_,?_⟩
        · simpa only [replay,hl,hv] using he
        · simp only [replay,hl,hv,Nat.succ_mul]
          exact Nat.add_le_add hc (Nat.add_le_add_right (hcount.trans hlB) 1)

theorem read_output_exact (m : FinTM2) (cfg : IndexedCfg m.Γ m.Λ m.σ)
    (output : List (m.Γ m.k₁)) (h : cfg.Represents (haltList m output)) :
    (cfg.bank m.k₁).read=(output,output.length) := by
  apply StackCells.read_exact
  simpa [haltList] using h.2.2 m.k₁

end AlteaLeanBridge
