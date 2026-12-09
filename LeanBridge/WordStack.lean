import TapeCost

/-! Stack primitives using the solver's word instructions. Register 0 is
the next free address, 1 is the symbol, 2 and 3 are scratch. The caller
handles empty stacks and reserves the address range for each stack. -/

namespace AlteaLeanBridge

open DistinctSums.Executable.BitRAM

private def oneWord (w : ℕ) : Word (w+1) :=
  ⟨1, Nat.one_lt_two_pow (by omega)⟩

def pushWord (w : ℕ) : Array (Instruction (w+1)) :=
  #[.const 2 (oneWord w), .store 0 1, .add 0 0 2]

def popWord (w : ℕ) : Array (Instruction (w+1)) :=
  #[.const 2 (oneWord w), .sub 0 0 2, .load 1 0]

def peekWord (w : ℕ) : Array (Instruction (w+1)) :=
  #[.const 2 (oneWord w), .sub 3 0 2, .load 1 3]

theorem push_word_spec (w : ℕ) (s : State (w+1)) (start : s.pc=0)
    (fits : (s.registers 0).val+1 < 2^(w+1)) :
    let r := (runWords (pushWord w) 3 s).value
    (r.registers 0).val=(s.registers 0).val+1 ∧
    ∀ addr, r.memory addr=if addr=s.registers 0 then s.registers 1 else s.memory addr := by
  rcases s with ⟨pc,regs,mem⟩
  change pc=0 at start
  subst pc
  refine ⟨?_,fun _ => rfl⟩
  change ((regs 0).val+1)%2^(w+1)=(regs 0).val+1
  exact Nat.mod_eq_of_lt fits

private theorem prev_address (w : ℕ) (addr : Word (w+1)) (pos : 0<addr.val) :
    (addr.val+2^(w+1)-1)%2^(w+1)=addr.val-1 := by
  have h : addr.val-1<2^(w+1) := (Nat.sub_le _ _).trans_lt addr.isLt
  rw [show addr.val+2^(w+1)-1=addr.val-1+2^(w+1) by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt h]

theorem pop_word_spec (w : ℕ) (s : State (w+1)) (start : s.pc=0)
    (pos : 0<(s.registers 0).val) :
    let r := (runWords (popWord w) 3 s).value
    let prev : Word (w+1) :=
      ⟨(s.registers 0).val-1,(Nat.sub_le _ _).trans_lt (s.registers 0).isLt⟩
    r.registers 0=prev ∧ r.registers 1=s.memory prev ∧ r.memory=s.memory := by
  rcases s with ⟨pc,regs,mem⟩
  change pc=0 at start
  subst pc
  let r := (runWords (popWord w) 3 ⟨0,regs,mem⟩).value
  let prev : Word (w+1) := ⟨(regs 0).val-1,(Nat.sub_le _ _).trans_lt (regs 0).isLt⟩
  change r.registers 0=prev ∧ r.registers 1=mem prev ∧ r.memory=mem
  have h : r.registers 0=prev := Fin.ext (prev_address w (regs 0) pos)
  exact ⟨h, (show r.registers 1=mem (r.registers 0) by rfl).trans (congrArg mem h), rfl⟩

theorem peek_word_spec (w : ℕ) (s : State (w+1)) (start : s.pc=0)
    (pos : 0<(s.registers 0).val) :
    let r := (runWords (peekWord w) 3 s).value
    let prev : Word (w+1) :=
      ⟨(s.registers 0).val-1,(Nat.sub_le _ _).trans_lt (s.registers 0).isLt⟩
    r.registers 0=s.registers 0 ∧ r.registers 1=s.memory prev ∧ r.memory=s.memory := by
  rcases s with ⟨pc,regs,mem⟩
  change pc=0 at start
  subst pc
  let r := (runWords (peekWord w) 3 ⟨0,regs,mem⟩).value
  let prev : Word (w+1) := ⟨(regs 0).val-1,(Nat.sub_le _ _).trans_lt (regs 0).isLt⟩
  change r.registers 0=regs 0 ∧ r.registers 1=mem prev ∧ r.memory=mem
  have h : r.registers 3=prev := Fin.ext (prev_address w (regs 0) pos)
  exact ⟨rfl, (show r.registers 1=mem (r.registers 3) by rfl).trans (congrArg mem h), rfl⟩

theorem stack_words_cost (w : ℕ) (s : State (w+1)) (r : Tariff) :
    ((runWords (pushWord w) 3 s).trace.cost r≤3*r.wordCost) ∧
    ((runWords (popWord w) 3 s).trace.cost r≤3*r.wordCost) ∧
    ((runWords (peekWord w) 3 s).trace.cost r≤3*r.wordCost) := by
  rw [Nat.mul_comm 3]
  exact ⟨run_words_cost _ _ _ _,run_words_cost _ _ _ _,run_words_cost _ _ _ _⟩

/-- Use one region per stack. There is no allocation or arithmetic
division in a stack operation: each region base is a preloaded constant,
and the pointer is already an absolute address. -/
def regionAddress {width offsetBits : ℕ} (j : Word width) (i : Word offsetBits) :
    Word (width+offsetBits) :=
  ⟨j.val*2^offsetBits+i.val, by
    rw [pow_add]
    have hi := i.isLt
    have hj := Nat.mul_le_mul_right (2^offsetBits) (Nat.succ_le_of_lt j.isLt)
    rw [Nat.succ_mul] at hj
    omega⟩

theorem region_address_injective {width offsetBits : ℕ}
    {j₁ j₂ : Word width} {i₁ i₂ : Word offsetBits}
    (h : regionAddress j₁ i₁=regionAddress j₂ i₂) : j₁=j₂ ∧ i₁=i₂ := by
  have he := congrArg Fin.val h
  change j₁.val*2^offsetBits+i₁.val=j₂.val*2^offsetBits+i₂.val at he
  have hi := congrArg (fun n => n % 2^offsetBits) he
  simp only [Nat.mul_comm _ (2^offsetBits),Nat.mul_add_mod,
    Nat.mod_eq_of_lt i₁.isLt,Nat.mod_eq_of_lt i₂.isLt] at hi
  have hj : j₁.val*2^offsetBits=j₂.val*2^offsetBits :=
    Nat.add_right_cancel (by simpa only [hi] using he)
  exact ⟨Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) hj),Fin.ext hi⟩

/-- Encode a member of a finite control or symbol type as a RAM word. -/
def codeWord {α : Type} [Fintype α] (index : α ≃ Fin (Fintype.card α))
    {w : ℕ} (hc : Fintype.card α≤2^w) (x : α) : Word w :=
  ⟨(index x).val,(index x).isLt.trans_le hc⟩

/-- The read-only part of the initial word store for a fixed callback.
The code outside the table is irrelevant. -/
def callbackStore {α β : Type} [Fintype α] [Fintype β]
    (dom : α ≃ Fin (Fintype.card α)) (cod : β ≃ Fin (Fintype.card β))
    {w : ℕ} (hc : Fintype.card β≤2^w) (f : α → β) (addr : Word w) : Word w :=
  if h : addr.val<Fintype.card α then codeWord cod hc (f (dom.symm ⟨addr.val,h⟩))
  else ⟨0,Nat.two_pow_pos _⟩

def readCallback (w : ℕ) : Array (Instruction w) := #[.load 1 0]

/-- One RAM load evaluates the fixed callback once register 0 holds its
argument code. The initial table is independent of the problem input. -/
theorem callback_load_spec {α β : Type} [Fintype α] [Fintype β]
    (dom : α ≃ Fin (Fintype.card α)) (cod : β ≃ Fin (Fintype.card β))
    {w : ℕ} (hd : Fintype.card α≤2^w) (hc : Fintype.card β≤2^w) (f : α → β)
    (s : State w) (start : s.pc=0) (x : α)
    (argument : s.registers 0=codeWord dom hd x)
    (stored : s.memory=callbackStore dom cod hc f) :
    (runWords (readCallback w) 1 s).value.registers 1=codeWord cod hc (f x) := by
  rcases s with ⟨pc,regs,mem⟩
  change pc=0 at start
  subst pc
  change regs 0=codeWord dom hd x at argument
  change mem=callbackStore dom cod hc f at stored
  change mem (regs 0)=_
  rw [stored,argument]
  simp [callbackStore,codeWord,(dom x).isLt]

end AlteaLeanBridge
