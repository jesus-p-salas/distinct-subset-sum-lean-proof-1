import WordLine

/-! Dispatch and compose the compiled word blocks for every transition.
Control continuations carry the next label and state as static metadata.
Stack pointers and live symbols are kept in the shared word store. -/

namespace AlteaLeanBridge

open Turing DistinctSums.Executable.BitRAM

structure ControlTable (Λ σ : Type) (w : ℕ) where
  code : Λ × σ → Word (w+1)
  cases : List (Λ × σ)
  complete : ∀ x, x∈cases
  injective : Function.Injective code

def compileStep (m : FinTM2) {w : ℕ} (layout : StackLayout m.K w)
    (symbols : HeadTable m.Γ w) (control : ControlTable m.Λ m.σ w)
    (l : m.Λ) (v : m.σ) : WordContinuation m.Λ m.σ w :=
  fun s =>
    let tag := runWords #[.const 0 (control.code (l,v))] 1 {s with pc := 0}
    let candidates := control.cases.map
      (fun x => (control.code x,compileLine layout symbols (m.m x.1) x.2))
    let picked := selectLabel w tag.value candidates
    let exec := match picked.value with
      | none => (⟨((none,v),s),.empty⟩ : Run _)
      | some body => body s
    ⟨exec.value,tag.trace thenᵣ picked.trace thenᵣ exec.trace⟩

noncomputable def stepWords (m : FinTM2) {w : ℕ}
    (symbols : HeadTable m.Γ w) (control : ControlTable m.Λ m.σ w) : ℕ :=
  1+3*control.cases.length+symbols.commandWords*commandBudget m

theorem compiled_step_exact (m : FinTM2) {w : ℕ} (layout : StackLayout m.K w)
    (symbols : HeadTable m.Γ w) (control : ControlTable m.Λ m.σ w)
    (l : m.Λ) (v : m.σ) (s : State (w+1)) (bank : ∀ k, StackCells (m.Γ k))
    (ref : ∀ k, List (m.Γ k)) (hbank : BankRep layout symbols.cellCode s bank)
    (hrep : ∀ k, (bank k).Represents (ref k))
    (fits : LineFits layout.capacity (m.m l) v bank) (r : Tariff) :
    let result := compileStep m layout symbols control l v s
    let cfg := TM2.stepAux (m.m l) v ref
    result.value.1=(cfg.l,cfg.var) ∧
    (∃ next, BankRep layout symbols.cellCode result.value.2 next ∧
      ∀ k, (next k).Represents (cfg.stk k)) ∧
    result.trace.cost r≤r.wordCost*stepWords m symbols control := by
  let _ : Fintype m.Λ := m.ΛFin
  let tag := runWords #[.const 0 (control.code (l,v))] 1 {s with pc := 0}
  have ht : tag.value.registers 0=control.code (l,v) := rfl
  obtain ⟨hp,hpc⟩ := select_coded_label w tag.value control.cases control.code
    control.injective (fun x => compileLine layout symbols (m.m x.1) x.2) (l,v)
    (control.complete _) ht r
  obtain ⟨he,hb,hc⟩ := compile_line_exact layout symbols (m.m l) v s bank ref hbank hrep fits r
  have hl : lineBound (m.m l)≤commandBudget m :=
    Finset.le_sup (f := fun x : m.Λ => lineBound (m.m x)) (Finset.mem_univ l)
  have htag := run_words_cost (#[.const 0 (control.code (l,v))] :
    Array (Instruction (w+1))) r 1 {s with pc := 0}
  simp only [compileStep,tag] at hp ⊢
  rw [hp]
  refine ⟨he,hb,?_⟩
  simp only [Trace.cost,stepWords,Nat.mul_add]
  have total := Nat.add_le_add htag
    (Nat.add_le_add hpc (hc.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hl))))
  simpa only [Nat.add_assoc,← Nat.mul_add] using total

/-- Start at the selected continuation and compose its word blocks. -/
def runCompiled (m : FinTM2) {w : ℕ} (layout : StackLayout m.K w)
    (symbols : HeadTable m.Γ w) (control : ControlTable m.Λ m.σ w) :
    ℕ → (Option m.Λ × m.σ) → WordContinuation m.Λ m.σ w
  | 0, cv => fun s => ⟨(cv,s),.empty⟩
  | _+1, (none,v) => fun s => ⟨((none,v),s),.empty⟩
  | fuel+1, (some l,v) => fun s =>
    let step := compileStep m layout symbols control l v s
    let rest := runCompiled m layout symbols control fuel step.value.1 step.value.2
    ⟨rest.value,step.trace thenᵣ rest.trace⟩

theorem run_compiled_exact (m : FinTM2) {w : ℕ} (layout : StackLayout m.K w)
    (symbols : HeadTable m.Γ w) (control : ControlTable m.Λ m.σ w)
    (initial : m.Cfg) (limit : ℕ)
    (fits : ∀ t ref (bank : ∀ k, StackCells (m.Γ k)),
      t<limit →
      (fun z => Option.bind z m.step)^[t] (some initial)=some ref →
      (∀ k, (bank k).Represents (ref.stk k)) →
      ∀ l, LineFits layout.capacity (m.m l) ref.var bank)
    (r : Tariff) (n fuel elapsed : ℕ) (hf : n≤fuel) (within : elapsed+n≤limit)
    (ref finish : m.Cfg) (s : State (w+1)) (bank : ∀ k, StackCells (m.Γ k))
    (hprefix : (fun z => Option.bind z m.step)^[elapsed] (some initial)=some ref)
    (hbank : BankRep layout symbols.cellCode s bank)
    (hrep : ∀ k, (bank k).Represents (ref.stk k))
    (h : (fun z => Option.bind z m.step)^[n] (some ref)=some finish) (halt : finish.l=none) :
    let result := runCompiled m layout symbols control fuel (ref.l,ref.var) s
    result.value.1=(finish.l,finish.var) ∧
    (∃ next, BankRep layout symbols.cellCode result.value.2 next ∧
      ∀ k, (next k).Represents (finish.stk k)) ∧
    result.trace.cost r≤r.wordCost*(n*stepWords m symbols control) := by
  let advance := fun z => Option.bind z m.step
  induction n generalizing fuel elapsed ref s bank with
  | zero =>
    simp only [Function.iterate_zero,id_eq,Option.some.injEq] at h
    subst ref
    cases fuel <;> simp only [runCompiled,halt,Trace.cost,Nat.zero_mul,Nat.mul_zero,le_refl,and_true]
    all_goals exact ⟨trivial,bank,hbank,hrep⟩
  | succ n ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rcases ref with ⟨label,v,source⟩
      rw [Function.iterate_succ_apply] at h
      change advance^[n] (m.step ⟨label,v,source⟩)=some finish at h
      cases label with
      | none =>
        change advance^[n] none=some finish at h
        rw [Function.iterate_fixed (f := advance) (x := none) (by rfl)] at h
        cases h
      | some l =>
        let next := TM2.stepAux (m.m l) v source
        let stepped := compileStep m layout symbols control l v s
        have fitLine := fits elapsed ⟨some l,v,source⟩ bank (by omega) hprefix hrep l
        obtain ⟨hctl,⟨post,hpost,hpostrep⟩,hcost⟩ :=
          compiled_step_exact m layout symbols control l v s bank source hbank hrep fitLine r
        have hmore : advance^[elapsed+1] (some initial)=some next := by
          rw [Function.iterate_succ_apply', show advance^[elapsed] (some initial)=
            some ⟨some l,v,source⟩ from hprefix]
          rfl
        obtain ⟨he,hb,hc⟩ := ih fuel (elapsed+1) (Nat.le_of_succ_le_succ hf) (by omega)
          next stepped.value.2 post hmore hpost hpostrep h
        change stepped.value.1=(next.l,next.var) at hctl
        simp only [runCompiled,Trace.cost]
        change _ ∧ _ ∧ stepped.trace.cost r+
          (runCompiled m layout symbols control fuel stepped.value.1 stepped.value.2).trace.cost r≤_
        rw [hctl]
        refine ⟨he,hb,?_⟩
        rw [Nat.succ_mul,Nat.mul_add,Nat.add_comm (r.wordCost*(n*stepWords m symbols control))]
        exact Nat.add_le_add hcost hc

/-- A uniform region size leaves all pointer cells in the upper half of
the address space. The region index is fixed by the machine. -/
def uniformStackLayout {K : Type} (high low : ℕ) (index : K → Word high)
    (unique : Function.Injective index) : StackLayout K (high+low) where
  slot k := ⟨2^(high+low)+(index k).val,by
    rw [pow_succ]
    have ha := (index k).isLt
    have hb : 2^high≤(2:ℕ)^(high+low) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
    omega⟩
  base k := ⟨(index k).val*2^low,by
    rw [pow_succ, pow_add (2:ℕ) high low]
    have hp := Nat.mul_lt_mul_of_pos_right (index k).isLt (Nat.two_pow_pos low)
    omega⟩
  capacity _ := 2^low
  fits k := by
    change (index k).val*2^low+2^low≤2^(high+low+1)
    have hp := Nat.mul_le_mul_right (2^low) (Nat.succ_le_of_lt (index k).isLt)
    rw [Nat.succ_mul,← pow_add] at hp
    exact hp.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  uniqueSlots := by
    intro i j h
    apply unique
    apply Fin.ext
    have hs := congrArg Fin.val h
    exact Nat.add_left_cancel hs
  slotOutside i j := by
    right
    change (index j).val*2^low+2^low≤2^(high+low)+(index i).val
    have hp := Nat.mul_le_mul_right (2^low) (Nat.succ_le_of_lt (index j).isLt)
    rw [Nat.succ_mul,← pow_add] at hp
    exact hp.trans (Nat.le_add_right _ _)
  disjoint i j h := by
    have hn : (index i).val≠(index j).val := fun eq => h (unique (Fin.ext eq))
    change (index i).val*2^low+2^low≤(index j).val*2^low ∨
      (index j).val*2^low+2^low≤(index i).val*2^low
    rcases Nat.lt_or_gt_of_ne hn with hl|hr
    · left
      exact (Nat.succ_mul _ _).symm.le.trans (Nat.mul_le_mul_right _ hl)
    · right
      exact (Nat.succ_mul _ _).symm.le.trans (Nat.mul_le_mul_right _ hr)

noncomputable def makeHeadTable {K : Type} [Fintype K] {Γ : K → Type}
    [∀ k, Fintype (Γ k)] (w : ℕ) (fit : ∀ k, Fintype.card (Γ k)<2^(w+1)) :
    HeadTable Γ w where
  code k := stackSymbolWord (Fintype.equivFin (Γ k)) (fit k)
  cases _ := Finset.univ.toList
  complete _ _ := Finset.mem_toList.mpr (Finset.mem_univ _)
  injective k := stack_symbol_word_injective _ (fit k)
  emptyCode _ := rfl
  maxCases := Finset.univ.sup (fun k : K => Fintype.card (Option (Γ k)))
  bounded k := by
    rw [Finset.length_toList,Finset.card_univ]
    exact Finset.le_sup (f := fun k : K => Fintype.card (Option (Γ k))) (Finset.mem_univ k)

noncomputable def makeControlTable (Λ σ : Type) [Fintype Λ] [Fintype σ]
    (w : ℕ) (fit : Fintype.card (Λ × σ)≤2^(w+1)) :
    ControlTable Λ σ w where
  code := codeWord (Fintype.equivFin (Λ × σ)) fit
  cases := Finset.univ.toList
  complete _ := Finset.mem_toList.mpr (Finset.mem_univ _)
  injective := by
    intro a b h
    have eq := congrArg (fun x : Word (w+1) => x.val) h
    exact (Fintype.equivFin (Λ × σ)).injective (Fin.ext eq)

open DistinctSums.Executable.BitRAM.Arithmetic

structure Allocation (m : FinTM2) (w : ℕ) where
  layout : StackLayout m.K w
  symbols : HeadTable m.Γ w
  control : ControlTable m.Λ m.σ w

noncomputable def headCasesBudget (m : FinTM2) (finite : ∀ k, Fintype (m.Γ k)) : ℕ :=
  let _ : Fintype m.K := m.kFin
  let _ : ∀ k, Fintype (m.Γ k) := finite
  Finset.univ.sup (fun k : m.K => Fintype.card (Option (m.Γ k)))

noncomputable def controlCasesBudget (m : FinTM2) : ℕ :=
  let _ : Fintype m.Λ := m.ΛFin
  let _ : Fintype m.σ := m.σFin
  Fintype.card (m.Λ × m.σ)

/-- A concrete simultaneous allocation for the stack region and all
finite control and symbol codes. Its fixed part depends only on the
machine. Its variable part is logarithmic in the operand width. -/
theorem allocate_word_machine (m : FinTM2) (finite : ∀ k, Fintype (m.Γ k)) (C : ℕ) :
    ∃ fixed : ℕ, ∀ b,
      let lo := 2*bits b+bits (2+6*(C+1)*commandBudget m)
      let w := fixed+lo
      ∃ a : Allocation m w,
        (∀ k, a.layout.capacity k=2^lo) ∧ a.symbols.maxCases=headCasesBudget m finite ∧
          a.control.cases.length=controlCasesBudget m := by
  let _ : Fintype m.K := m.kFin
  let _ : Fintype m.Λ := m.ΛFin
  let _ : Fintype m.σ := m.σFin
  let _ : ∀ k, Fintype (m.Γ k) := finite
  let h := Fintype.card m.K+Fintype.card (m.Λ × m.σ)+
    Finset.univ.sup (fun k : m.K => Fintype.card (m.Γ k))
  refine ⟨h,fun b => ?_⟩
  let lo := 2*bits b+bits (2+6*(C+1)*commandBudget m)
  let w := h+lo
  have he : 2^h≤(2:ℕ)^(w+1) :=
    Nat.pow_le_pow_right (by decide) (by dsimp only [w]; omega)
  have hf : Fintype.card m.K≤2^h := by
    refine le_trans ?_ (Nat.lt_two_pow_self (n := h)).le
    dsimp only [h]
    omega
  let equiv := Fintype.equivFin m.K
  let index : m.K → Word h := codeWord equiv hf
  have unique : Function.Injective index := by
    intro i j eq
    have hval := congrArg (fun x : Word h => x.val) eq
    exact equiv.injective (Fin.ext hval)
  have hsymbols (k : m.K) : Fintype.card (m.Γ k)<2^(w+1) := by
    have hc : Fintype.card (m.Γ k)≤
        Finset.univ.sup (fun j : m.K => Fintype.card (m.Γ j)) :=
      Finset.le_sup (f := fun j : m.K => Fintype.card (m.Γ j)) (Finset.mem_univ k)
    have hn : Fintype.card (m.Γ k)≤h := by dsimp only [h]; omega
    exact (hn.trans_lt (Nat.lt_two_pow_self (n := h))).trans_le he
  have hcontrol : Fintype.card (m.Λ × m.σ)≤2^(w+1) := by
    have hc : Fintype.card (m.Λ × m.σ)≤h := by dsimp only [h]; omega
    exact hc.trans ((Nat.lt_two_pow_self (n := h)).le.trans he)
  refine ⟨⟨uniformStackLayout h lo index unique,makeHeadTable w hsymbols,
    makeControlTable m.Λ m.σ w hcontrol⟩,fun _ => rfl,rfl,?_⟩
  change (Finset.univ : Finset (m.Λ × m.σ)).toList.length=Fintype.card (m.Λ × m.σ)
  rw [Finset.length_toList,Finset.card_univ]

/-- The trace of the word compiler is bounded by the actual number of
source transitions when the allocated input bank represents the input. -/
theorem run_allocated_exact (m : FinTM2) {w : ℕ} (layout : StackLayout m.K w)
    (symbols : HeadTable m.Γ w) (control : ControlTable m.Λ m.σ w)
    (input : List (m.Γ m.k₀)) (b C n : ℕ) (hb : 0<b) (hin : input.length≤2*b)
    (room : ∀ k, layout.capacity k=2^(2*bits b+bits (2+6*(C+1)*commandBudget m)))
    (finish : m.Cfg)
    (h : (fun z => Option.bind z m.step)^[n] (some (initList m input))=some finish)
    (halt : finish.l=none) (bound : n≤C*((input.length+1)*bits input.length))
    (s : State (w+1)) (bank : ∀ k, StackCells (m.Γ k))
    (hbank : BankRep layout symbols.cellCode s bank)
    (hrep : ∀ k, (bank k).Represents ((initList m input).stk k)) (r : Tariff) :
    let result := runCompiled m layout symbols control
      (C*((input.length+1)*bits input.length)) (some m.main,m.initialState) s
    result.value.1=(finish.l,finish.var) ∧
    (∃ next, BankRep layout symbols.cellCode result.value.2 next ∧
      ∀ k, (next k).Represents (finish.stk k)) ∧
    result.trace.cost r≤r.wordCost*(n*stepWords m symbols control) := by
  refine run_compiled_exact m layout symbols control (initList m input)
    (C*((input.length+1)*bits input.length)) ?_ r n _ 0 bound (by simpa using bound)
    _ _ s bank rfl hbank hrep h halt
  intro t cfg memories ht hrun hmem l
  let idx : IndexedCfg m.Γ m.Λ m.σ := ⟨cfg.l,cfg.var,memories⟩
  have fit := reachable_line_fits m input b C t hb hin ht.le cfg idx ⟨rfl,rfl,hmem⟩ hrun l
  have eq : layout.capacity=(fun _ => 2^(2*bits b+bits (2+6*(C+1)*commandBudget m))) :=
    funext room
  rw [eq]
  exact fit

end AlteaLeanBridge
