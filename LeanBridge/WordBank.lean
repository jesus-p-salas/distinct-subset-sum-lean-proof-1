import BinaryTransport

/-! Relate the indexed stacks to the solver's actual word store. Only
live cells matter, so pop needs no clearing writes. -/

namespace AlteaLeanBridge

open DistinctSums.Executable.BitRAM

/-- Cells are at base plus their stack offset. Register 0 holds the next
free absolute address for the selected stack. -/
def WordStackRep {α : Type} {w : ℕ} (code : α → Word w)
    (base : ℕ) (s : State w) (stack : StackCells α) : Prop :=
  (s.registers 0).val=base+stack.depth ∧
  ∀ i (a : Word w) x, i<stack.depth → a.val=base+i →
    stack.cells i=some x → s.memory a=code x

theorem word_stack_push {α : Type} (w : ℕ) (code : α → Word (w+1))
    (base : ℕ) (s : State (w+1)) (stack : StackCells α) (x : α)
    (h : WordStackRep code base s stack) (start : s.pc=0)
    (arg : s.registers 1=code x) (fits : base+stack.depth+1 < 2^(w+1)) :
    WordStackRep code base (runWords (pushWord w) 3 s).value (stack.push x) := by
  obtain ⟨hptr,hmem⟩ := h
  obtain ⟨hptr',hmem'⟩ := push_word_spec w s start (hptr ▸ fits)
  refine ⟨by simp only [hptr',hptr,StackCells.push,Nat.add_assoc],?_⟩
  intro i a y hi ha hy
  change i<stack.depth+1 at hi
  change Function.update stack.cells stack.depth (some x) i=some y at hy
  rw [hmem' a]
  by_cases hi' : i=stack.depth
  · subst i
    have ha' : a=s.registers 0 := Fin.ext (ha.trans hptr.symm)
    rw [Function.update_self,Option.some.injEq] at hy
    simp [ha',arg,hy]
  · have ha' : a≠s.registers 0 := by
      intro he
      have he' := congrArg Fin.val he
      omega
    rw [ite_eq_right ha']
    rw [Function.update_of_ne hi'] at hy
    exact hmem i a y (by omega) ha hy

theorem word_stack_pop {α : Type} (w : ℕ) (code : α → Word (w+1))
    (base : ℕ) (s : State (w+1)) (stack : StackCells α) (x : α)
    (h : WordStackRep code base s stack) (start : s.pc=0)
    (nonempty : 0<stack.depth) (top : stack.peek=some x) :
    let out := (runWords (popWord w) 3 s).value
    WordStackRep code base out stack.pop ∧ out.registers 1=code x := by
  obtain ⟨hptr,hmem⟩ := h
  have hp : 0<(s.registers 0).val := by omega
  obtain ⟨hptr',hval,hmem'⟩ := pop_word_spec w s start hp
  let prev : Word (w+1) := ⟨(s.registers 0).val-1,(Nat.sub_le _ _).trans_lt (s.registers 0).isLt⟩
  have hprev : prev.val=base+(stack.depth-1) := by dsimp only [prev]; omega
  have ht : stack.cells (stack.depth-1)=some x := by
    simpa [StackCells.peek,nonempty.ne'] using top
  refine ⟨⟨?_,?_⟩,hval.trans (hmem _ prev x (by omega) hprev ht)⟩
  · exact (congrArg Fin.val hptr').trans hprev
  · intro i a y hi ha hy
    rw [hmem']
    exact hmem i a y (by change i<stack.depth-1 at hi; omega) ha hy

theorem word_stack_peek {α : Type} (w : ℕ) (code : α → Word (w+1))
    (base : ℕ) (s : State (w+1)) (stack : StackCells α) (x : α)
    (h : WordStackRep code base s stack) (start : s.pc=0)
    (nonempty : 0<stack.depth) (top : stack.peek=some x) :
    let out := (runWords (peekWord w) 3 s).value
    WordStackRep code base out stack ∧ out.registers 1=code x := by
  obtain ⟨hptr,hmem⟩ := h
  have hp : 0<(s.registers 0).val := by omega
  obtain ⟨hptr',hval,hmem'⟩ := peek_word_spec w s start hp
  let prev : Word (w+1) := ⟨(s.registers 0).val-1,(Nat.sub_le _ _).trans_lt (s.registers 0).isLt⟩
  have hprev : prev.val=base+(stack.depth-1) := by dsimp only [prev]; omega
  have ht : stack.cells (stack.depth-1)=some x := by
    simpa [StackCells.peek,nonempty.ne'] using top
  refine ⟨⟨(congrArg Fin.val hptr').trans hptr,?_⟩,hval.trans (hmem _ prev x (by omega) hprev ht)⟩
  intro i a y hi ha hy
  rw [hmem']
  exact hmem i a y hi ha hy

/-- Test the selected stack's base in register 4 before dereferencing the
top. Empty input returns the zero symbol code and leaves the pointer in
place. Reserve zero when assigning codes to stored symbols. -/
def guardedStackRead (w : ℕ) (remove : Bool) : Array (Instruction (w+1)) :=
  let pointer : Register := if remove then 0 else 3
  #[.equal 3 0 4,.branchZero 3 2 6,
    .const 2 ⟨1,Nat.one_lt_two_pow (by omega)⟩,.sub pointer 0 2,.load 1 pointer,.halt,
    .const 1 ⟨0,Nat.two_pow_pos _⟩,.halt]

private theorem test_fits (w : ℕ) (test : Bool) : test.toNat<2^(w+1) := by
  cases test
  · exact Nat.two_pow_pos _
  · exact Nat.one_lt_two_pow (by omega)

private def afterStackTest (w : ℕ) (s : State (w+1)) (test : Bool) : State (w+1) :=
  ⟨1,fun r => if r=3 then ⟨test.toNat,test_fits w test⟩ else s.registers r,s.memory⟩

open private toWord writeReg in step
private theorem guarded_first (w : ℕ) (remove : Bool) (s : State (w+1)) (start : s.pc=0) :
    step (guardedStackRead w remove) s=
      some (afterStackTest w s (decide (s.registers 0=s.registers 4))) := by
  rcases s with ⟨pc,regs,mem⟩
  change pc=0 at start
  subst pc
  let eq := decide (regs 0=regs 4)
  change some (writeReg ⟨0,regs,mem⟩ 3 (toWord _ eq.toNat))=
    some (afterStackTest w ⟨0,regs,mem⟩ eq)
  simp [writeReg,afterStackTest,toWord,Nat.mod_eq_of_lt (test_fits w eq)]

theorem guarded_read_empty (w : ℕ) (remove : Bool) (s : State (w+1)) (start : s.pc=0)
    (empty : s.registers 0=s.registers 4) :
    let out := (runWords (guardedStackRead w remove) 6 s).value
    out.registers 0=s.registers 0 ∧ (out.registers 1).val=0 ∧ out.memory=s.memory := by
  rcases s with ⟨pc,regs,mem⟩
  change pc=0 at start
  subst pc
  change regs 0=regs 4 at empty
  rw [runWords,guarded_first _ _ _ rfl,decide_eq_true empty]
  exact ⟨rfl,rfl,rfl⟩

theorem guarded_read_nonempty (w : ℕ) (remove : Bool) (s : State (w+1)) (start : s.pc=0)
    (nonempty : s.registers 0≠s.registers 4) :
    let out := (runWords (guardedStackRead w remove) 6 s).value
    let plain := (runWords (if remove then popWord w else peekWord w) 3 s).value
    out.registers 0=plain.registers 0 ∧ out.registers 1=plain.registers 1 ∧
      out.memory=plain.memory := by
  rcases s with ⟨pc,regs,mem⟩
  change pc=0 at start
  subst pc
  change regs 0≠regs 4 at nonempty
  rw [runWords,guarded_first _ _ _ rfl,decide_eq_false nonempty]
  cases remove <;> exact ⟨rfl,rfl,rfl⟩

theorem guarded_read_cost (w : ℕ) (remove : Bool) (s : State (w+1)) (r : Tariff) :
    (runWords (guardedStackRead w remove) 6 s).trace.cost r≤r.wordCost*6 :=
  run_words_cost _ _ _ _

theorem guarded_word_stack_read {α : Type} (w : ℕ) (remove : Bool)
    (code : α → Word (w+1)) (base : ℕ) (s : State (w+1)) (stack : StackCells α)
    (xs : List α) (href : stack.Represents xs)
    (h : WordStackRep code base s stack) (start : s.pc=0) (baseReg : (s.registers 4).val=base) :
    let out := (runWords (guardedStackRead w remove) 6 s).value
    WordStackRep code base out (if remove then stack.pop else stack) ∧
      out.registers 1=(xs.head?.map code).getD 0 := by
  let out := (runWords (guardedStackRead w remove) 6 s).value
  have hd := StackCells.represented_depth href
  have hp := h.1
  cases xs with
  | nil =>
    have hz : stack.depth=0 := hd
    have he : s.registers 0=s.registers 4 := Fin.ext (by omega)
    obtain ⟨ha,hb,hc⟩ := guarded_read_empty w remove s start he
    refine ⟨⟨?_,?_⟩,Fin.ext hb⟩
    · have ha' := congrArg Fin.val ha
      cases remove <;> simp_all [StackCells.pop]
    · intro i a x hi
      cases remove <;> simp_all [StackCells.pop]
  | cons x xs =>
    have hn : 0<stack.depth := by rw [hd]; exact Nat.succ_pos _
    have he : s.registers 0≠s.registers 4 := by
      intro hb
      have he' := congrArg Fin.val hb
      omega
    have ht : stack.peek=some x := StackCells.represents_peek href
    obtain ⟨ha,hb,hc⟩ := guarded_read_nonempty w remove s start he
    cases remove with
    | false =>
      obtain ⟨⟨hptr,hmem⟩,hx⟩ := word_stack_peek w code base s stack x h start hn ht
      exact ⟨⟨(congrArg Fin.val ha).trans hptr,fun i a y hi haddr hy =>
        (congrFun hc a).trans (hmem i a y hi haddr hy)⟩,hb.trans hx⟩
    | true =>
      obtain ⟨⟨hptr,hmem⟩,hx⟩ := word_stack_pop w code base s stack x h start hn ht
      exact ⟨⟨(congrArg Fin.val ha).trans hptr,fun i a y hi haddr hy =>
        (congrFun hc a).trans (hmem i a y hi haddr hy)⟩,hb.trans hx⟩

/-- Store the stack pointer in a fixed memory cell. This lets a program
select a stack without occupying a register for each stack in the machine. -/
def pushSlot (w : ℕ) (slot symbol : Word (w+1)) : Array (Instruction (w+1)) :=
  #[.const 5 slot,.load 0 5,.const 1 symbol,
    .const 2 ⟨1,Nat.one_lt_two_pow (by omega)⟩,.store 0 1,.add 0 0 2,.store 5 0]

theorem push_slot_memory (w : ℕ) (slot symbol : Word (w+1)) (s : State (w+1))
    (start : s.pc=0) (fit : (s.memory slot).val+1<2^(w+1)) (a : Word (w+1)) :
    let next : Word (w+1) := ⟨(s.memory slot).val+1,fit⟩
    (runWords (pushSlot w slot symbol) 7 s).value.memory a=
      if a=slot then next else if a=s.memory slot then symbol else s.memory a := by
  rcases s with ⟨pc,regs,mem⟩
  change pc=0 at start
  subst pc
  let next : Word (w+1) := ⟨((mem slot).val+1)%2^(w+1),Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  have hnext : next=(⟨(mem slot).val+1,fit⟩ : Word (w+1)) :=
    Fin.ext (Nat.mod_eq_of_lt fit)
  change (if a=slot then next else if a=mem slot then symbol else mem a)=_
  rw [hnext]

theorem push_slot_cost (w : ℕ) (slot symbol : Word (w+1)) (s : State (w+1)) (r : Tariff) :
    (runWords (pushSlot w slot symbol) 7 s).trace.cost r≤r.wordCost*7 :=
  run_words_cost _ _ _ _

/-- Select a stack by its pointer slot, then use the guarded word program.
The saved pointer can be committed after dispatch consumes the read code. -/
def readSlot (w : ℕ) (remove : Bool) (slot base : Word (w+1))
    (s : State (w+1)) : Run (State (w+1)) :=
  let select := runWords #[.const 5 slot,.load 0 5,.const 4 base] 3 {s with pc := 0}
  let read := runWords (guardedStackRead w remove) 6 {select.value with pc := 0}
  ⟨read.value,select.trace thenᵣ read.trace⟩

theorem read_slot_exact {α : Type} (w : ℕ) (remove : Bool) (code : α → Word (w+1))
    (slot base : Word (w+1)) (s : State (w+1)) (stack : StackCells α) (xs : List α)
    (href : stack.Represents xs)
    (hptr : (s.memory slot).val=base.val+stack.depth)
    (hmem : ∀ i (a : Word (w+1)) x, i<stack.depth → a.val=base.val+i →
      stack.cells i=some x → s.memory a=code x) :
    let result := (readSlot w remove slot base s).value
    WordStackRep code base.val result (if remove then stack.pop else stack) ∧
      result.registers 1=(xs.head?.map code).getD 0 ∧ result.memory=s.memory := by
  let sel := (runWords #[.const 5 slot,.load 0 5,.const 4 base] 3 {s with pc := 0}).value
  let state := {sel with pc := 0}
  have hsel : WordStackRep code base.val state stack := ⟨hptr,hmem⟩
  have hb : (state.registers 4).val=base.val := rfl
  obtain ⟨hr,hcode⟩ := guarded_word_stack_read w remove code base.val state stack xs href hsel rfl hb
  have hm : (runWords (guardedStackRead w remove) 6 state).value.memory=state.memory := by
    by_cases h : state.registers 0=state.registers 4
    · exact (guarded_read_empty w remove state rfl h).2.2
    · have hh := (guarded_read_nonempty w remove state rfl h).2.2
      cases remove <;> exact hh
  exact ⟨hr,hcode,hm⟩

theorem read_slot_cost (w : ℕ) (remove : Bool) (slot base : Word (w+1))
    (s : State (w+1)) (r : Tariff) :
    (readSlot w remove slot base s).trace.cost r≤r.wordCost*9 := by
  let select := runWords #[.const 5 slot,.load 0 5,.const 4 base] 3 {s with pc := 0}
  have hs := run_words_cost (#[.const 5 slot,.load 0 5,.const 4 base] :
    Array (Instruction (w+1))) r 3 {s with pc := 0}
  have hr := guarded_read_cost w remove {select.value with pc := 0} r
  exact (Nat.add_le_add hs hr).trans (by rw [← Nat.mul_add])

/-- Persist the selected stack's new pointer with a fixed-address store.
Control callbacks can use scratch registers without moving the pointer. -/
def commitPointer (w : ℕ) (slot : Word (w+1)) (s : State (w+1)) : Run (State (w+1)) :=
  runWords #[.const 5 slot,.store 5 0] 2 {s with pc := 0}

theorem commit_pointer_memory (w : ℕ) (slot : Word (w+1)) (s : State (w+1))
    (a : Word (w+1)) :
    (commitPointer w slot s).value.memory a=
      if a=slot then s.registers 0 else s.memory a := rfl

theorem commit_pointer_cost (w : ℕ) (slot : Word (w+1)) (s : State (w+1)) (r : Tariff) :
    (commitPointer w slot s).trace.cost r≤r.wordCost*2 :=
  run_words_cost _ _ _ _

/-- Read a stack through its pointer slot and save the resulting pointer.
The word-code and pointer changes are observable by subsequent blocks. -/
def accessSlot (w : ℕ) (remove : Bool) (slot base : Word (w+1)) (s : State (w+1)) :
    Run (State (w+1)) :=
  let read := readSlot w remove slot base s
  let write := commitPointer w slot read.value
  ⟨write.value,read.trace thenᵣ write.trace⟩

theorem access_slot_exact {α : Type} (w : ℕ) (remove : Bool) (code : α → Word (w+1))
    (slot base : Word (w+1)) (s : State (w+1)) (stack : StackCells α) (xs : List α)
    (href : stack.Represents xs) (hptr : (s.memory slot).val=base.val+stack.depth)
    (hmem : ∀ i (a : Word (w+1)) x, i<stack.depth → a.val=base.val+i →
      stack.cells i=some x → s.memory a=code x) :
    let result := (accessSlot w remove slot base s).value
    let updated := if remove then stack.pop else stack
    result.registers 1=(xs.head?.map code).getD 0 ∧
      (result.memory slot).val=base.val+updated.depth ∧
      ∀ a, a≠slot → result.memory a=s.memory a := by
  let read := readSlot w remove slot base s
  obtain ⟨hp,hcode,hm⟩ := read_slot_exact w remove code slot base s stack xs href hptr hmem
  change _ ∧ _ ∧ ∀ a, a≠slot → (commitPointer w slot read.value).value.memory a=s.memory a
  refine ⟨hcode,?_,?_⟩
  · have eq := commit_pointer_memory w slot read.value slot
    change ((commitPointer w slot read.value).value.memory slot).val=_
    rw [eq,ite_eq_left rfl]
    exact hp.1
  · intro a ha
    rw [commit_pointer_memory,ite_eq_right ha,hm]

theorem access_slot_cost (w : ℕ) (remove : Bool) (slot base : Word (w+1))
    (s : State (w+1)) (r : Tariff) :
    (accessSlot w remove slot base s).trace.cost r≤r.wordCost*11 := by
  exact (Nat.add_le_add (read_slot_cost w remove slot base s r)
    (commit_pointer_cost w slot (readSlot w remove slot base s).value r)).trans
      (by rw [← Nat.mul_add])

end AlteaLeanBridge
