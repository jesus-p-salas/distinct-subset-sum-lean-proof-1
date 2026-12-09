import WordTransport

/-! Finite word codes for the actual reachable alphabet of each stack,
including stacks whose declared symbol type is infinite. -/

namespace AlteaLeanBridge

open Turing
open DistinctSums.Executable.BitRAM

abbrev LiveSymbol (m : FinTM2) (k : m.K) :=
  { x : m.Γ k // (⟨k,x⟩ : Σ j,m.Γ j)∈inventory m }

noncomputable instance (m : FinTM2) (k : m.K) : Fintype (LiveSymbol m k) := by
  classical
  let inject : LiveSymbol m k → ↥(inventory m) := fun x => ⟨⟨k,x.val⟩,x.property⟩
  apply Fintype.ofInjective inject
  intro x y h
  apply Subtype.ext
  have h' : (⟨k,x.val⟩ : Σ j,m.Γ j)=⟨k,y.val⟩ := congrArg Subtype.val h
  exact eq_of_heq (Sigma.mk.inj h').2

theorem live_symbols_on_stack (m : FinTM2) (c : m.Cfg) (h : FiniteSymbols m c) (k : m.K)
    (x : m.Γ k) (hx : x∈c.stk k) :
    ∃ y : LiveSymbol m k, y.val=x :=
  ⟨⟨x,h k x hx⟩,rfl⟩

/-- The empty symbol uses zero. The code for an occupied cell starts at
one so that a guarded pop or peek can use the same table in both cases. -/
def stackSymbolWord {α : Type} [Fintype α] (index : α ≃ Fin (Fintype.card α))
    {w : ℕ} (fit : Fintype.card α<2^w) (sym : Option α) : Word w :=
  match sym with
  | none => ⟨0,Nat.two_pow_pos _⟩
  | some x => ⟨(index x).val+1,(Nat.succ_le_of_lt (index x).isLt).trans_lt fit⟩

theorem stack_symbol_word_injective {α : Type} [Fintype α] (index : α ≃ Fin (Fintype.card α))
    {w : ℕ} (fit : Fintype.card α<2^w) :
    Function.Injective (stackSymbolWord index fit) := by
  intro x y h
  have hv := congrArg Fin.val h
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some y =>
      change 0=(index y).val+1 at hv
      omega
  | some x =>
    cases y with
    | none =>
      change (index x).val+1=0 at hv
      omega
    | some y =>
      change (index x).val+1=(index y).val+1 at hv
      exact congrArg some (index.injective (Fin.ext (Nat.add_right_cancel hv)))

/-- Each stack's alphabet fits in a fixed number of bits even when the
numeric operands and the physical stack address space grow. -/
theorem stack_codes_exist (m : FinTM2) :
    ∃ w : ℕ, ∀ k, ∃ code : Option (LiveSymbol m k) → Word w,
      Function.Injective code ∧ (code none).val=0 := by
  let _ : Fintype m.K := m.kFin
  let width := Finset.univ.sup (fun k : m.K => Fintype.card (LiveSymbol m k))
  refine ⟨width,fun k => ?_⟩
  have h : Fintype.card (LiveSymbol m k) ≤ width :=
    Finset.le_sup (f := fun k : m.K => Fintype.card (LiveSymbol m k)) (Finset.mem_univ k)
  let fit := h.trans_lt (Nat.lt_two_pow_self (n := width))
  exact ⟨stackSymbolWord (Fintype.equivFin _) fit, stack_symbol_word_injective _ fit, rfl⟩

open private writes in inventory

/-- Restrict the declared stack alphabets to the finite symbols the fixed
machine can write. The callback domain of each resulting command is finite. -/
noncomputable def restrictLine (m : FinTM2) [Fintype m.σ]
    (q : TM2.Stmt m.Γ m.Λ m.σ) (inside : writes q⊆inventory m) :
    TM2.Stmt (LiveSymbol m) m.Λ m.σ := by
  classical
  letI : DecidableEq (Σ j,m.Γ j) := Classical.decEq _
  match q with
  | .push k f next =>
    exact .push k (fun v => ⟨f v,inside (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩))⟩)
      (restrictLine m next (Finset.subset_union_right.trans inside))
  | .peek k f next =>
    have h : writes next⊆inventory m := by simpa only [writes] using inside
    exact .peek k (fun v x => f v (x.map Subtype.val)) (restrictLine m next h)
  | .pop k f next =>
    have h : writes next⊆inventory m := by simpa only [writes] using inside
    exact .pop k (fun v x => f v (x.map Subtype.val)) (restrictLine m next h)
  | .load f next =>
    have h : writes next⊆inventory m := by simpa only [writes] using inside
    exact .load f (restrictLine m next h)
  | .branch f yes no =>
    exact .branch f (restrictLine m yes (Finset.subset_union_left.trans inside))
      (restrictLine m no (Finset.subset_union_right.trans inside))
  | .goto f => exact .goto f
  | .halt => exact .halt

def eraseSymbols (m : FinTM2) (c : TM2.Cfg (LiveSymbol m) m.Λ m.σ) : m.Cfg :=
  ⟨c.l,c.var,fun j => (c.stk j).map Subtype.val⟩

private theorem erase_update (m : FinTM2) (s : ∀ k, List (LiveSymbol m k))
    (k : m.K) (x : List (LiveSymbol m k)) :
    (fun j => (Function.update s k x j).map Subtype.val)=
      Function.update (fun j => (s j).map Subtype.val) k (x.map Subtype.val) := by
  funext j
  by_cases h : j=k
  · subst j
    simp only [Function.update_self]
  · rw [Function.update_of_ne h,Function.update_of_ne h]

theorem restrict_line_correct (m : FinTM2) [Fintype m.σ] (q : TM2.Stmt m.Γ m.Λ m.σ)
    (inside : writes q⊆inventory m) (v : m.σ) (s : ∀ k, List (LiveSymbol m k)) :
    eraseSymbols m (TM2.stepAux (restrictLine m q inside) v s)=
      TM2.stepAux q v (fun j => (s j).map Subtype.val) := by
  let _ : DecidableEq (Σ j,m.Γ j) := Classical.decEq _
  induction q generalizing v s with
  | push k f next ih =>
    rw [restrictLine,TM2.stepAux,ih,TM2.stepAux,erase_update]
    rfl
  | peek k f next ih =>
    have h : writes next⊆inventory m := by simpa only [writes] using inside
    rw [restrictLine,TM2.stepAux,ih h,TM2.stepAux,List.head?_map]
  | pop k f next ih =>
    have h : writes next⊆inventory m := by simpa only [writes] using inside
    rw [restrictLine,TM2.stepAux,ih h,TM2.stepAux,List.head?_map,erase_update,List.map_tail]
  | load f next ih =>
    have h : writes next⊆inventory m := by simpa only [writes] using inside
    rw [restrictLine,TM2.stepAux,ih h,TM2.stepAux]
  | branch f yes no ihY ihN =>
    cases h : f v
    · simpa only [restrictLine,TM2.stepAux,h,Bool.cond_false] using
        ihN (Finset.subset_union_right.trans inside) v s
    · simpa only [restrictLine,TM2.stepAux,h,Bool.cond_true] using
        ihY (Finset.subset_union_left.trans inside) v s
  | goto f => rw [restrictLine]; rfl
  | halt => rw [restrictLine]; rfl

/-- This tabulation is preprocessed for the fixed machine. Each query
then evaluates a stored entry using the finite argument index. -/
noncomputable def readROM {α β : Type} [Fintype α] (f : α → β) (x : α) : β :=
  let index := Fintype.equivFin α
  let entries := Array.ofFn (fun i => f (index.symm i))
  entries[(index x).val]'(by simpa only [Array.size_ofFn,entries] using (index x).isLt)

@[simp] theorem read_rom_exact {α β : Type} [Fintype α] (f : α → β) (x : α) :
    readROM f x=f x := by
  simp [readROM]

noncomputable def tabulateLine {K Λ σ : Type} {Γ : K → Type}
    [Fintype σ] [∀ k, Fintype (Γ k)] : TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | .push j f q => .push j (readROM f) (tabulateLine q)
  | .peek j f q => .peek j (fun v x => readROM (Function.uncurry f) (v,x)) (tabulateLine q)
  | .pop j f q => .pop j (fun v x => readROM (Function.uncurry f) (v,x)) (tabulateLine q)
  | .load f q => .load (readROM f) (tabulateLine q)
  | .branch f yes no => .branch (readROM f) (tabulateLine yes) (tabulateLine no)
  | .goto f => .goto (readROM f)
  | .halt => .halt

theorem tabulate_line_exact {K Λ σ : Type} {Γ : K → Type}
    [Fintype σ] [∀ k, Fintype (Γ k)] (q : TM2.Stmt Γ Λ σ) :
    tabulateLine q=q := by
  induction q <;> simp_all [tabulateLine,Function.uncurry] <;>
    funext x <;> exact read_rom_exact _ x

theorem finite_line_semantics (m : FinTM2) [Fintype m.σ] (q : TM2.Stmt m.Γ m.Λ m.σ)
    (inside : writes q⊆inventory m) (v : m.σ) (s : ∀ k, List (LiveSymbol m k)) :
    eraseSymbols m (TM2.stepAux (tabulateLine (restrictLine m q inside)) v s)=
      TM2.stepAux q v (fun j => (s j).map Subtype.val) := by
  rw [tabulate_line_exact,restrict_line_correct]

private theorem writes_at_label (m : FinTM2) (l : m.Λ) :
    @writes m.K m.Γ m.Λ m.σ m.σFin (m.m l) ⊆ inventory m := by
  let _ : Fintype m.Λ := m.ΛFin
  let _ : Fintype m.σ := m.σFin
  let _ : Fintype (m.Γ m.k₀) := m.Γk₀Fin
  let _ : DecidableEq (Σ j,m.Γ j) := Classical.decEq _
  intro x hx
  unfold inventory
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l,Finset.mem_univ l,hx⟩)

/-- Replace each stack's declared alphabet by its finite reachable subset.
The result uses the same control states and number of source transitions. -/
@[reducible] noncomputable def finiteMachine (m : FinTM2) : FinTM2 where
  K := m.K
  kDecidableEq := m.kDecidableEq
  kFin := m.kFin
  k₀ := m.k₀
  k₁ := m.k₁
  Γ := LiveSymbol m
  Λ := m.Λ
  ΛFin := m.ΛFin
  main := m.main
  σ := m.σ
  σFin := m.σFin
  initialState := m.initialState
  Γk₀Fin := inferInstanceAs (Fintype (LiveSymbol m m.k₀))
  m l := @restrictLine m m.σFin (m.m l) (writes_at_label m l)

theorem finite_machine_step (m : FinTM2) (cfg : (finiteMachine m).Cfg) :
    ((finiteMachine m).step cfg).map (eraseSymbols m)=m.step (eraseSymbols m cfg) := by
  rcases cfg with ⟨l,v,s⟩
  cases l with
  | none => rfl
  | some l =>
    change some (eraseSymbols m (TM2.stepAux (@restrictLine m m.σFin (m.m l)
      (writes_at_label m l)) v s))=some (TM2.stepAux (m.m l) v (fun j => (s j).map Subtype.val))
    exact congrArg some (@restrict_line_correct m m.σFin (m.m l) (writes_at_label m l) v s)

theorem finite_machine_iterate (m : FinTM2) (cfg : (finiteMachine m).Cfg) (t : ℕ) :
    ((fun z => Option.bind z (finiteMachine m).step)^[t] (some cfg)).map (eraseSymbols m)=
      (fun z => Option.bind z m.step)^[t] (some (eraseSymbols m cfg)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← ih]
    let prev := (fun z => Option.bind z (finiteMachine m).step)^[t] (some cfg)
    change (prev.bind (finiteMachine m).step).map (eraseSymbols m)=
      (prev.map (eraseSymbols m)).bind m.step
    cases prev with
    | none => rfl
    | some cfg => exact finite_machine_step m cfg

theorem finite_machine_preserves_steps (m : FinTM2) (cfg : (finiteMachine m).Cfg)
    (ref : m.Cfg) (t : ℕ)
    (h : (fun z => Option.bind z m.step)^[t] (some (eraseSymbols m cfg))=some ref) :
    ∃ out, (fun z => Option.bind z (finiteMachine m).step)^[t] (some cfg)=some out ∧
      eraseSymbols m out=ref := by
  rw [← finite_machine_iterate] at h
  cases he : (fun z => Option.bind z (finiteMachine m).step)^[t] (some cfg) with
  | none =>
    rw [he] at h
    cases h
  | some out =>
    rw [he] at h
    exact ⟨out,rfl,Option.some.inj h⟩

def liftInput (m : FinTM2) (input : List (m.Γ m.k₀)) :
    List ((finiteMachine m).Γ (finiteMachine m).k₀) :=
  input.attach.map (fun x => ⟨x.val,init_finite_symbols m input m.k₀ x.val
    (by simpa [initList] using x.property)⟩)

theorem lift_input_exact (m : FinTM2) (input : List (m.Γ m.k₀)) :
    eraseSymbols m (initList (finiteMachine m) (liftInput m input))=initList m input := by
  have hmap : (liftInput m input).map Subtype.val=input := by
    simp [liftInput,List.map_map,Function.comp_def]
  change TM2.Cfg.mk _ _ _=_
  congr 1
  funext k
  by_cases hk : k=m.k₀
  · subst k
    simpa [initList,finiteMachine] using hmap
  · simp [initList,finiteMachine,hk]

/-- The tested label is in register 0. The last instruction makes the
choice using the word RAM's branch semantics. -/
def labelTest (w : ℕ) (key : Word (w+1)) : Array (Instruction (w+1)) :=
  #[.const 1 key,.equal 2 0 1,.branchZero 2 3 4]

open private toWord writeReg in step
theorem label_test_exact (w : ℕ) (key : Word (w+1)) (s : State (w+1)) :
    (runWords (labelTest w key) 3 {s with pc := 0}).value.pc=
      if s.registers 0=key then 4 else 3 := by
  rcases s with ⟨pc,regs,mem⟩
  let n := (decide (regs 0=key)).toNat
  change (if n%2^(w+1)=0 then 3 else 4)=_
  by_cases h : regs 0=key
  · have hn : n=1 := by simp [n,h]
    have hfit : 1<2^(w+1) := Nat.one_lt_two_pow (by omega)
    simp [hn,Nat.mod_eq_of_lt hfit,h]
  · have hn : n=0 := by simp [n,h]
    simp [hn,h]

/-- A finite label dispatch using only an equality and branch per
static table row. The payload is the chosen continuation. -/
def selectLabel {α : Type} (w : ℕ) (s : State (w+1)) :
    List (Word (w+1) × α) → Run (Option α)
  | [] => ⟨none,.empty⟩
  | (key,value)::rest =>
    let test := runWords (labelTest w key) 3 {s with pc := 0}
    if test.value.pc=4 then ⟨some value,test.trace⟩
    else
      let later := selectLabel w s rest
      ⟨later.value,test.trace thenᵣ later.trace⟩

theorem select_label_exact {α : Type} (w : ℕ) (s : State (w+1))
    (cases : List (Word (w+1) × α)) (r : Tariff) :
    (selectLabel w s cases).value=
      (cases.find? (fun entry => decide (s.registers 0=entry.1))).map Prod.snd ∧
    (selectLabel w s cases).trace.cost r≤r.wordCost*(3*cases.length) := by
  induction cases with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons entry rest ih =>
    obtain ⟨key,value⟩ := entry
    have hc := run_words_cost (labelTest w key) r 3 {s with pc := 0}
    simp only [selectLabel,label_test_exact]
    by_cases h : s.registers 0=key
    · refine ⟨by simp [h],?_⟩
      rw [ite_eq_left h]
      exact hc.trans (Nat.mul_le_mul_left _ (by simp))
    · refine ⟨by simp [h,ih.1],?_⟩
      simp only [h,ite_false,Nat.reduceEqDiff,Trace.cost]
      rw [List.length_cons,Nat.mul_succ,Nat.mul_add,Nat.add_comm (r.wordCost*(3*rest.length))]
      exact Nat.add_le_add hc ih.2

/-- The dispatcher returns the entry for a finite code. All rows and
continuations are fixed with the machine. -/
theorem select_coded_label {α β : Type} (w : ℕ) (s : State (w+1))
    (keys : List α) (code : α → Word (w+1)) (injective : Function.Injective code)
    (f : α → β) (x : α) (present : x∈keys) (value : s.registers 0=code x)
    (r : Tariff) :
    let run := selectLabel w s (keys.map (fun k => (code k,f k)))
    run.value=some (f x) ∧ run.trace.cost r≤r.wordCost*(3*keys.length) := by
  obtain ⟨he,hc⟩ := select_label_exact w s (keys.map (fun k => (code k,f k))) r
  refine ⟨he.trans ?_,by simpa only [List.length_map] using hc⟩
  clear he hc
  induction keys with
  | nil => cases present
  | cons k keys ih =>
    by_cases h : x=k
    · subst k
      simp [value]
    · have hn : code x≠code k := fun hcode => h (injective hcode)
      simpa only [List.map_cons,List.find?_cons,value,hn,decide_false,Bool.false_eq_true,
        ite_false] using ih (List.mem_cons.mp present |>.resolve_left h)

/-- Load a fixed register from a scratch or pointer slot. -/
def loadFromSlot (w : ℕ) (dst : Register) (slot : Word (w+1))
    (s : State (w+1)) : Run (State (w+1)) :=
  runWords #[.const 5 slot,.load dst 5] 2 {s with pc := 0}

theorem load_from_slot (w : ℕ) (dst : Register) (slot : Word (w+1))
    (s : State (w+1)) :
    (loadFromSlot w dst slot s).value.registers dst=s.memory slot ∧
      (loadFromSlot w dst slot s).value.memory=s.memory := by
  rcases s with ⟨pc,regs,mem⟩
  constructor
  · change (if dst=dst then mem slot else if dst=5 then slot else regs dst)=_
    simp
  · rfl

/-- Dispatch on a label or a control value stored in word memory, including
the two instructions that read its dedicated slot. -/
def dispatchSlot {β : Type} (w : ℕ) (slot : Word (w+1)) (s : State (w+1))
    (cases : List (Word (w+1) × β)) : Run (Option β) :=
  let loaded := loadFromSlot w 0 slot s
  let picked := selectLabel w loaded.value cases
  ⟨picked.value,loaded.trace thenᵣ picked.trace⟩

theorem dispatch_slot_exact {α β : Type} (w : ℕ) (slot : Word (w+1)) (s : State (w+1))
    (keys : List α) (code : α → Word (w+1)) (injective : Function.Injective code)
    (f : α → β) (x : α) (present : x∈keys) (value : s.memory slot=code x)
    (r : Tariff) :
    let run := dispatchSlot w slot s (keys.map (fun k => (code k,f k)))
    run.value=some (f x) ∧ run.trace.cost r≤r.wordCost*(2+3*keys.length) := by
  let loaded := loadFromSlot w 0 slot s
  have ht := (load_from_slot w 0 slot s).1.trans value
  obtain ⟨he,hc⟩ := select_coded_label w loaded.value keys code injective f x present ht r
  have hs := run_words_cost (#[.const 5 slot,.load 0 5] :
    Array (Instruction (w+1))) r 2 {s with pc := 0}
  exact ⟨he,(Nat.add_le_add hs hc).trans (by rw [← Nat.mul_add])⟩

end AlteaLeanBridge
