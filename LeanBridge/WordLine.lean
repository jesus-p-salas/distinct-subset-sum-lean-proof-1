import SymbolCodes

/-! Lower stack commands to the word RAM with a fixed per-stack layout.
The layout reserves a pointer cell outside every stack region. -/

namespace AlteaLeanBridge

open Turing DistinctSums.Executable.BitRAM

structure StackLayout (K : Type) (w : ℕ) where
  slot : K → Word (w+1)
  base : K → Word (w+1)
  capacity : K → ℕ
  fits : ∀ k, (base k).val+capacity k ≤ 2^(w+1)
  uniqueSlots : Function.Injective slot
  slotOutside : ∀ i j, (slot i).val<(base j).val ∨ (base j).val+capacity j≤(slot i).val
  disjoint : ∀ i j, i≠j → (base i).val+capacity i≤(base j).val ∨
    (base j).val+capacity j≤(base i).val

section Representation

variable {K : Type} {Γ : K → Type} {w : ℕ}

def BankRep (layout : StackLayout K w) (code : ∀ k, Γ k → Word (w+1))
    (s : State (w+1)) (bank : ∀ k, StackCells (Γ k)) : Prop :=
  ∀ k, (bank k).depth<layout.capacity k ∧
    (s.memory (layout.slot k)).val=(layout.base k).val+(bank k).depth ∧
    ∀ i (a : Word (w+1)) x, i<(bank k).depth → a.val=(layout.base k).val+i →
      (bank k).cells i=some x → s.memory a=code k x

private theorem outside_slots (layout : StackLayout K w) {i j : K} {a : Word (w+1)}
    (lo : (layout.base j).val≤a.val) (hi : a.val<(layout.base j).val+layout.capacity j) :
    a≠layout.slot i := by
  intro h
  rw [h] at lo hi
  rcases layout.slotOutside i j with ho|ho <;> omega

private theorem cell_ne_of_regions (layout : StackLayout K w) {i j : K} (different : i≠j)
    {a b : Word (w+1)}
    (alo : (layout.base i).val≤a.val) (ahi : a.val<(layout.base i).val+layout.capacity i)
    (blo : (layout.base j).val≤b.val) (bhi : b.val<(layout.base j).val+layout.capacity j) :
    a≠b := by
  intro h
  rw [h] at alo ahi
  rcases layout.disjoint i j different with hd|hd <;> omega

variable [DecidableEq K]

theorem ram_push_bank (layout : StackLayout K w) (code : ∀ k, Γ k → Word (w+1))
    (s : State (w+1)) (bank : ∀ k, StackCells (Γ k)) (h : BankRep layout code s bank)
    (k : K) (x : Γ k) (room : (bank k).depth+1<layout.capacity k) :
    let result := runWords (pushSlot w (layout.slot k) (code k x)) 7 {s with pc := 0}
    BankRep layout code result.value (Function.update bank k ((bank k).push x)) := by
  let slot := layout.slot k
  let ptr := s.memory slot
  obtain ⟨oldDepth,oldPtr,oldMem⟩ := h k
  change ptr.val=(layout.base k).val+(bank k).depth at oldPtr
  have fit : ptr.val+1<2^(w+1) := by
    rw [oldPtr]
    have hbound := layout.fits k
    omega
  have hw := push_slot_memory w slot (code k x) {s with pc := 0} rfl fit
  have ptLo : (layout.base k).val≤ptr.val := by omega
  have ptHi : ptr.val<(layout.base k).val+layout.capacity k := by
    omega
  dsimp only
  unfold BankRep
  intro j
  by_cases hj : j=k
  · subst j
    rw [Function.update_self]
    change (bank k).depth+1<layout.capacity k ∧ _ ∧ _
    refine ⟨room,?_,?_⟩
    · rw [hw slot,ite_eq_left rfl]
      change ptr.val+1=(layout.base k).val+((bank k).depth+1)
      omega
    · intro i a y hi ha hy
      change i<(bank k).depth+1 at hi
      change Function.update (bank k).cells (bank k).depth (some x) i=some y at hy
      have hslot : a≠slot := outside_slots layout (i:=k) (j:=k) (by omega) (by omega)
      rw [hw a,ite_eq_right hslot]
      by_cases hp : i=(bank k).depth
      · subst i
        rw [Function.update_self,Option.some.injEq] at hy
        have he : a=ptr := Fin.ext (ha.trans oldPtr.symm)
        change (if a=ptr then code k x else s.memory a)=code k y
        simp [he,hy]
      · have he : a≠ptr := by
          intro eq
          have hv : a.val=ptr.val := congrArg Fin.val eq
          omega
        rw [ite_eq_right he]
        rw [Function.update_of_ne hp] at hy
        exact oldMem _ _ _ (by omega) ha hy
  · rw [Function.update_of_ne hj]
    obtain ⟨hjDepth,hjPtr,hjMem⟩ := h j
    refine ⟨hjDepth,?_,?_⟩
    · have hpoint : layout.slot j ≠ ptr := (outside_slots layout ptLo ptHi).symm
      rw [hw (layout.slot j),ite_eq_right (fun h => hj (layout.uniqueSlots h)),ite_eq_right hpoint]
      exact hjPtr
    · intro i a y hi ha hy
      have haLo : (layout.base j).val≤a.val := by omega
      have haHi : a.val<(layout.base j).val+layout.capacity j := by omega
      have hs : a≠slot := outside_slots layout haLo haHi
      have he : a≠ptr := cell_ne_of_regions layout hj haLo haHi ptLo ptHi
      rw [hw a,ite_eq_right hs,ite_eq_right he]
      exact hjMem _ _ _ hi ha hy

theorem ram_read_bank (layout : StackLayout K w) (code : ∀ k, Γ k → Word (w+1))
    (s : State (w+1)) (bank : ∀ k, StackCells (Γ k)) (h : BankRep layout code s bank)
    (k : K) (remove : Bool) (xs : List (Γ k)) (href : (bank k).Represents xs) :
    let result := accessSlot w remove (layout.slot k) (layout.base k) s
    let target := if remove then (bank k).pop else bank k
    BankRep layout code result.value (Function.update bank k target) ∧
      result.value.registers 1=(xs.head?.map (code k)).getD 0 := by
  let result := accessSlot w remove (layout.slot k) (layout.base k) s
  let target := if remove then (bank k).pop else bank k
  obtain ⟨depth,ptr,mem⟩ := h k
  obtain ⟨hread,hptr,hframe⟩ :=
    access_slot_exact w remove (code k) (layout.slot k) _ s _ xs href ptr mem
  have hd : target.depth≤(bank k).depth := by cases remove <;> simp [target,StackCells.pop]
  refine ⟨?_,hread⟩
  intro j
  by_cases hj : j=k
  · subst j
    rw [Function.update_self]
    refine ⟨hd.trans_lt depth,hptr,?_⟩
    intro i a x hi ha hs
    change i<target.depth at hi
    have hslot : a≠layout.slot k := outside_slots layout (j:=k) (by omega) (by omega)
    have he : target.cells=(bank k).cells := by cases remove <;> rfl
    rw [hframe a hslot]
    exact mem _ _ _ (hi.trans_le hd) ha (by simpa only [← he] using hs)
  · rw [Function.update_of_ne hj]
    obtain ⟨depth',ptr',mem'⟩ := h j
    refine ⟨depth',?_,?_⟩
    · rw [hframe (layout.slot j) (fun h => hj (layout.uniqueSlots h))]
      exact ptr'
    · intro i a x hi ha hs
      have hslot : a≠layout.slot k := outside_slots layout (j:=j) (by omega) (by omega)
      rw [hframe a hslot]
      exact mem' _ _ _ hi ha hs

end Representation

section Compiler

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} {w : ℕ}

/-- Finite symbol cases for every stack. Zero is reserved for an empty read. -/
structure HeadTable (Γ : K → Type) (w : ℕ) where
  code : ∀ k, Option (Γ k) → Word (w+1)
  cases : ∀ k, List (Option (Γ k))
  complete : ∀ k x, x∈cases k
  injective : ∀ k, Function.Injective (code k)
  emptyCode : ∀ k, code k none=0
  maxCases : ℕ
  bounded : ∀ k, (cases k).length≤maxCases

def HeadTable.cellCode (table : HeadTable Γ w) : ∀ k, Γ k → Word (w+1) :=
  fun k x => table.code k (some x)

def HeadTable.commandWords (table : HeadTable Γ w) : ℕ := 13+3*table.maxCases

/-- Copy the read symbol from register 1 into the dispatch register. -/
def copyToKey (w : ℕ) (s : State (w+1)) : Run (State (w+1)) :=
  runWords #[.const 2 0,.add 0 1 2] 2 {s with pc := 0}

theorem copy_to_key_exact (w : ℕ) (s : State (w+1)) :
    (copyToKey w s).value.registers 0=s.registers 1 ∧
      (copyToKey w s).value.memory=s.memory := by
  rcases s with ⟨pc,regs,mem⟩
  refine ⟨Fin.ext ?_,rfl⟩
  change ((regs 1).val+0)%2^(w+1)=(regs 1).val
  simpa only [Nat.add_zero] using Nat.mod_eq_of_lt (regs 1).isLt

abbrev WordContinuation (Λ σ : Type) (w : ℕ) :=
  State (w+1) → Run ((Option Λ × σ) × State (w+1))

private def continueRead (layout : StackLayout K w) (table : HeadTable Γ w)
    (k : K) (remove : Bool) (returnControl : σ)
    (next : Option (Γ k) → WordContinuation Λ σ w) : WordContinuation Λ σ w :=
  fun s =>
    let read := accessSlot w remove (layout.slot k) (layout.base k) s
    let copied := copyToKey w read.value
    let matchCase := selectLabel w copied.value ((table.cases k).map
      (fun x => (table.code k x,next x)))
    let result : Run ((Option Λ × σ) × State (w+1)) := match matchCase.value with
      | none => ⟨((none,returnControl),read.value),.empty⟩
      | some run => run read.value
    ⟨result.value,read.trace thenᵣ copied.trace thenᵣ matchCase.trace thenᵣ result.trace⟩

/-- Specialize a source line to its finite control value. A push has a
constant symbol and the read cases contain a continuation for each fixed
symbol code. The selected continuation executes its actual word blocks. -/
def compileLine (layout : StackLayout K w) (table : HeadTable Γ w) :
    TM2.Stmt Γ Λ σ → σ → WordContinuation Λ σ w
  | .push k f next, v => fun s =>
    let push := runWords (pushSlot w (layout.slot k) (table.cellCode k (f v))) 7 {s with pc := 0}
    let result := compileLine layout table next v push.value
    ⟨result.value,push.trace thenᵣ result.trace⟩
  | .peek k f next, v =>
    continueRead layout table k false v (fun x => compileLine layout table next (f v x))
  | .pop k f next, v =>
    continueRead layout table k true v (fun x => compileLine layout table next (f v x))
  | .load f next, v => compileLine layout table next (f v)
  | .branch f yes no, v =>
    if f v then compileLine layout table yes v else compileLine layout table no v
  | .goto f, v => fun s => ⟨((some (f v),v),s),.empty⟩
  | .halt, v => fun s => ⟨((none,v),s),.empty⟩

private theorem continue_read_exact (layout : StackLayout K w) (table : HeadTable Γ w)
    (k : K) (remove : Bool) (v : σ)
    (next : Option (Γ k) → WordContinuation Λ σ w) (s : State (w+1))
    (bank : ∀ k, StackCells (Γ k)) (h : BankRep layout table.cellCode s bank)
    (xs : List (Γ k)) (hr : (bank k).Represents xs) (r : Tariff) :
    let read := (accessSlot w remove (layout.slot k) (layout.base k) s).value
    let updated := Function.update bank k (if remove then (bank k).pop else bank k)
    let result := continueRead layout table k remove v next s
    BankRep layout table.cellCode read updated ∧
      result.value=(next xs.head? read).value ∧
      result.trace.cost r≤r.wordCost*table.commandWords+(next xs.head? read).trace.cost r := by
  let read := accessSlot w remove (layout.slot k) (layout.base k) s
  let copied := copyToKey w read.value
  obtain ⟨hb,hs⟩ := ram_read_bank layout table.cellCode s bank h k remove xs hr
  have ht : read.value.registers 1=table.code k xs.head? := by
    cases xs with
    | nil => simpa [table.emptyCode] using hs
    | cons x xs => exact hs
  obtain ⟨he,hc⟩ := select_coded_label w copied.value (table.cases k) (table.code k)
    (table.injective k) next xs.head? (table.complete k _) ((copy_to_key_exact w _).1.trans ht) r
  have hread := access_slot_cost w remove (layout.slot k) (layout.base k) s r
  have hcopy := run_words_cost (#[.const 2 0,.add 0 1 2] :
    Array (Instruction (w+1))) r 2 {read.value with pc := 0}
  refine ⟨hb,?_,?_⟩
  · simp only [continueRead,read,copied] at he ⊢
    rw [he]
  · simp only [continueRead,read,copied] at he ⊢
    rw [he]
    simp only [Trace.cost]
    have hc' := hc.trans (Nat.mul_le_mul_left r.wordCost
      (Nat.mul_le_mul_left 3 (table.bounded k)))
    have cost := Nat.add_le_add hread (Nat.add_le_add hcopy hc')
    change read.trace.cost r+
      (copied.trace.cost r+((selectLabel w copied.value ((table.cases k).map
        (fun x => (table.code k x,next x)))).trace.cost r+
          (next xs.head? read.value).trace.cost r))≤_
    rw [show r.wordCost*table.commandWords=
      r.wordCost*11+(r.wordCost*2+r.wordCost*(3*table.maxCases)) by
        simp only [HeadTable.commandWords,Nat.mul_add]; ring]
    exact (by simpa only [read,copied,copyToKey,← Nat.add_assoc] using
      Nat.add_le_add_right cost ((next xs.head? read.value).trace.cost r))

/-- Every compiled line has the source semantics and a fixed word cost.
Its postcondition is compositional across lines on the same word store. -/
theorem compile_line_exact (layout : StackLayout K w) (table : HeadTable Γ w)
    (q : TM2.Stmt Γ Λ σ) (v : σ) (s : State (w+1))
    (bank : ∀ k, StackCells (Γ k)) (ref : ∀ k, List (Γ k))
    (hbank : BankRep layout table.cellCode s bank)
    (hrep : ∀ k, (bank k).Represents (ref k))
    (fits : LineFits layout.capacity q v bank) (r : Tariff) :
    let result := compileLine layout table q v s
    let cfg := TM2.stepAux q v ref
    result.value.1=(cfg.l,cfg.var) ∧
    (∃ next, BankRep layout table.cellCode result.value.2 next ∧
      ∀ k, (next k).Represents (cfg.stk k)) ∧
    result.trace.cost r≤r.wordCost*(table.commandWords*lineBound q) := by
  induction q generalizing v s bank ref with
  | push k f q ih =>
    obtain ⟨room,rem⟩ := fits
    let push := runWords (pushSlot w (layout.slot k) (table.cellCode k (f v))) 7 {s with pc := 0}
    have hb := ram_push_bank layout table.cellCode s bank hbank k (f v) room
    have hr := update_represents hrep k (StackCells.represents_push (hrep k) (f v))
    obtain ⟨he,hn,hc⟩ := ih v push.value _ _ hb hr rem
    refine ⟨he,hn,?_⟩
    have hp := push_slot_cost w (layout.slot k) (table.cellCode k (f v)) {s with pc := 0} r
    have hm : r.wordCost*7≤r.wordCost*table.commandWords :=
      Nat.mul_le_mul_left _ (by unfold HeadTable.commandWords; omega)
    change push.trace.cost r+_≤r.wordCost*(table.commandWords*(lineBound q+1))
    rw [Nat.mul_succ,Nat.mul_add,Nat.add_comm (r.wordCost*(table.commandWords*lineBound q))]
    exact Nat.add_le_add (hp.trans hm) hc
  | peek k f q ih =>
    let read := (accessSlot w false (layout.slot k) (layout.base k) s).value
    obtain ⟨hb,he,hc⟩ :=
      continue_read_exact layout table k false v (fun x => compileLine layout table q (f v x))
        s bank hbank (ref k) (hrep k) r
    have hb' : BankRep layout table.cellCode read bank := by
      simpa only [Bool.false_eq_true,ite_false,Function.update_eq_self] using hb
    have hp := StackCells.represents_peek (hrep k)
    have hf : LineFits layout.capacity q (f v (ref k).head?) bank := by
      simpa only [LineFits,hp] using fits
    obtain ⟨hctl,hn,ht⟩ := ih _ read _ _ hb' hrep hf
    simp only [compileLine,TM2.stepAux,lineBound]
    rw [he]
    refine ⟨hctl,hn,hc.trans ?_⟩
    rw [Nat.mul_succ,Nat.mul_add,Nat.add_comm (r.wordCost*(table.commandWords*lineBound q))]
    exact Nat.add_le_add_left ht _
  | pop k f q ih =>
    let read := (accessSlot w true (layout.slot k) (layout.base k) s).value
    let bank' := Function.update bank k ((bank k).pop)
    obtain ⟨hb,he,hc⟩ :=
      continue_read_exact layout table k true v (fun x => compileLine layout table q (f v x))
        s bank hbank (ref k) (hrep k) r
    have hp := StackCells.represents_peek (hrep k)
    have hf : LineFits layout.capacity q (f v (ref k).head?) bank' := by
      simpa only [LineFits,hp] using fits
    have hr := update_represents hrep k (StackCells.represents_pop (hrep k))
    obtain ⟨hctl,hn,ht⟩ := ih _ read _ _ hb hr hf
    simp only [compileLine,TM2.stepAux,lineBound]
    rw [he]
    refine ⟨hctl,hn,hc.trans ?_⟩
    rw [Nat.mul_succ,Nat.mul_add,Nat.add_comm (r.wordCost*(table.commandWords*lineBound q))]
    exact Nat.add_le_add_left ht _
  | load f q ih =>
    obtain ⟨he,hn,hc⟩ := ih (f v) s bank ref hbank hrep fits
    exact ⟨he,hn,hc.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_succ _)))⟩
  | branch f yes no ihY ihN =>
    cases he : f v
    · have hf : LineFits layout.capacity no v bank := by
        simpa only [LineFits,he,Bool.false_eq_true,ite_false] using fits
      obtain ⟨hx,hn,hc⟩ := ihN v s bank ref hbank hrep hf
      have hl : lineBound no≤max (lineBound yes) (lineBound no)+1 :=
        (le_max_right _ _).trans (Nat.le_succ _)
      simpa only [compileLine,TM2.stepAux,lineBound,he,Bool.false_eq_true,ite_false,Bool.cond_false] using
        And.intro hx (And.intro hn (hc.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hl))))
    · have hf : LineFits layout.capacity yes v bank := by
        simpa only [LineFits,he,ite_true] using fits
      obtain ⟨hx,hn,hc⟩ := ihY v s bank ref hbank hrep hf
      have hl : lineBound yes≤max (lineBound yes) (lineBound no)+1 :=
        (le_max_left _ _).trans (Nat.le_succ _)
      simpa only [compileLine,TM2.stepAux,lineBound,he,ite_true,Bool.cond_true] using
        And.intro hx (And.intro hn (hc.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hl))))
  | goto f => exact ⟨rfl,⟨bank,hbank,hrep⟩,Nat.zero_le _⟩
  | halt => exact ⟨rfl,⟨bank,hbank,hrep⟩,Nat.zero_le _⟩

end Compiler

end AlteaLeanBridge
