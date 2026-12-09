import WordBank

/-! Complete scatter/gather transport between disjoint word buffers.
Each move spells out its source, destination and fixed symbol-table base. -/

namespace AlteaLeanBridge

open DistinctSums.Executable.BitRAM

structure SymbolMove (w : ℕ) where
  source : Word w
  destination : Word w
  table : Word w

def SymbolMove.program {w : ℕ} (move : SymbolMove w) : Array (Instruction w) :=
  #[.const 0 move.source,.const 1 move.destination,.const 3 move.table,.load 2 0,
    .add 2 2 3,.load 2 2,.store 1 2]

def SymbolMove.run {w : ℕ} (move : SymbolMove w) (s : State w) : Run (State w) :=
  runWords move.program transportWords {s with pc := 0}

theorem symbol_move_memory {w : ℕ} (move : SymbolMove w) (s : State w)
    (fits : (s.memory move.source).val+move.table.val<2^w) (a : Word w) :
    let index : Word w := ⟨(s.memory move.source).val+move.table.val,fits⟩
    (move.run s).value.memory a=
      if a=move.destination then s.memory index else s.memory a := by
  let address : Word w :=
    ⟨((s.memory move.source).val+move.table.val)%2^w,Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  have he : address=(⟨(s.memory move.source).val+move.table.val,fits⟩ : Word w) :=
    Fin.ext (Nat.mod_eq_of_lt fits)
  change (if a=move.destination then s.memory address else s.memory a)=_
  rw [he]

def copySymbols {w : ℕ} : List (SymbolMove w) → State w → Run (State w)
  | [], s => ⟨s,.empty⟩
  | move::rest, s =>
    let moved := move.run s
    let copied := copySymbols rest moved.value
    ⟨copied.value,moved.trace thenᵣ copied.trace⟩

theorem copy_symbols_cost {w : ℕ} (moves : List (SymbolMove w)) (s : State w) (r : Tariff) :
    (copySymbols moves s).trace.cost r≤r.wordCost*(transportWords*moves.length) := by
  induction moves generalizing s with
  | nil => simp [copySymbols,Trace.cost]
  | cons move rest ih =>
    have h₁ := run_words_cost move.program r transportWords {s with pc := 0}
    have h₂ := ih (move.run s).value
    change (move.run s).trace.cost r+(copySymbols rest (move.run s).value).trace.cost r≤_
    rw [List.length_cons, Nat.mul_succ, Nat.mul_add,
      Nat.add_comm (r.wordCost*(transportWords*rest.length))]
    exact Nat.add_le_add h₁ h₂

def SymbolMove.tableIndex {w : ℕ} (move : SymbolMove w) (memory : Word w → Word w)
    (fits : (memory move.source).val+move.table.val<2^w) : Word w :=
  ⟨(memory move.source).val+move.table.val,fits⟩

/-- The relevant table entry and the source both lie outside the
destination region. The condition permits source and table sharing. -/
def StableSources {w : ℕ} (moves : List (SymbolMove w)) (memory : Word w → Word w) : Prop :=
  ∀ a ∈ moves, ∀ b ∈ moves, b.destination≠a.source ∧
    b.destination.val≠(memory a.source).val+a.table.val

theorem copy_symbols_preserves_outside {w : ℕ}
    (moves : List (SymbolMove w)) (s : State w)
    (fits : ∀ move ∈ moves, (s.memory move.source).val+move.table.val<2^w)
    (separate : StableSources moves s.memory)
    (a : Word w) (ha : ∀ move ∈ moves, a≠move.destination) :
    (copySymbols moves s).value.memory a=s.memory a := by
  induction moves generalizing s with
  | nil => rfl
  | cons move rest ih =>
    have hm := fits move List.mem_cons_self
    have hmem := symbol_move_memory move s hm
    have hs (v : SymbolMove w) (hv : v∈rest) :
        (move.run s).value.memory v.source=s.memory v.source := by
      rw [hmem,ite_eq_right (separate v (List.mem_cons_of_mem _ hv) move
        List.mem_cons_self).1.symm]
    change (copySymbols rest (move.run s).value).value.memory a=s.memory a
    rw [ih (move.run s).value, hmem, ite_eq_right (ha move List.mem_cons_self)]
    · intro v hv
      rw [hs v hv]
      exact fits v (List.mem_cons_of_mem _ hv)
    · intro v hv b hb
      rw [hs v hv]
      exact separate v (List.mem_cons_of_mem _ hv) b (List.mem_cons_of_mem _ hb)
    · exact fun v hv => ha v (List.mem_cons_of_mem _ hv)

/-- If each destination is written once, every output has the symbol
looked up in the original input and conversion-table memory. -/
theorem copy_symbols_exact {w : ℕ}
    (moves : List (SymbolMove w)) (s : State w)
    (fits : ∀ move ∈ moves, (s.memory move.source).val+move.table.val<2^w)
    (separate : StableSources moves s.memory)
    (unique : (moves.map SymbolMove.destination).Nodup)
    (v : SymbolMove w) (hv : v∈moves) :
    (copySymbols moves s).value.memory v.destination=
      s.memory (v.tableIndex s.memory (fits v hv)) := by
  induction moves generalizing s with
  | nil => cases hv
  | cons move rest ih =>
    have hm := fits move List.mem_cons_self
    have hmem := symbol_move_memory move s hm
    have hs (a : SymbolMove w) (ha : a∈rest) :
        (move.run s).value.memory a.source=s.memory a.source := by
      rw [hmem,ite_eq_right (separate a (List.mem_cons_of_mem _ ha) move
        List.mem_cons_self).1.symm]
    have hfits (a : SymbolMove w) (ha : a∈rest) :
        ((move.run s).value.memory a.source).val+a.table.val<2^w := by
      rw [hs a ha]
      exact fits a (List.mem_cons_of_mem _ ha)
    have hsep : StableSources rest (move.run s).value.memory := by
      intro a ha b hb
      rw [hs a ha]
      exact separate a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    obtain ⟨hhead,htail⟩ := List.nodup_cons.mp unique
    change (copySymbols rest (move.run s).value).value.memory v.destination=_
    rcases List.mem_cons.mp hv with he|hv'
    · subst v
      rw [copy_symbols_preserves_outside rest (move.run s).value hfits hsep]
      · simp [hmem,SymbolMove.tableIndex]
      · intro a ha hh
        exact hhead (hh ▸ List.mem_map_of_mem ha)
    · rw [ih (move.run s).value hfits hsep htail hv']
      let code := v.tableIndex s.memory (fits v hv)
      have hi : v.tableIndex (move.run s).value.memory (hfits v hv')=code := by
        exact Fin.ext (congrArg (fun x : Word w => x.val+v.table.val) (hs v hv'))
      rw [hi,hmem,ite_eq_right]
      intro he
      exact (separate v hv move List.mem_cons_self).2.symm (congrArg Fin.val he)

def bufferMoves {w n : ℕ} (src dst : Fin n → Word w) (table : Word w) :
    List (SymbolMove w) :=
  List.ofFn (fun i => ⟨src i,dst i,table⟩)

/-- Transport an entire buffer by position. The source and destination
position functions may run in opposite directions, as needed for an
LSBF stream and a downward-reading stack. -/
theorem copy_buffer_exact {α : Type} {w n : ℕ} (s : State w)
    (src dst : Fin n → Word w) (table : Word w)
    (buf : Fin n → α) (sourceCode : α → ℕ) (destCode : α → Word w)
    (hs : ∀ i, (s.memory (src i)).val=sourceCode (buf i))
    (hf : ∀ i, sourceCode (buf i)+table.val<2^w)
    (ht : ∀ i, s.memory ⟨sourceCode (buf i)+table.val,hf i⟩=destCode (buf i))
    (sep : ∀ i j, dst j≠src i ∧ (dst j).val≠sourceCode (buf i)+table.val)
    (unique : Function.Injective dst) (r : Tariff) :
    let run := copySymbols (bufferMoves src dst table) s
    (∀ i, run.value.memory (dst i)=destCode (buf i)) ∧
      run.trace.cost r≤r.wordCost*(transportWords*n) := by
  let moves := bufferMoves src dst table
  have hf' (mv : SymbolMove w) (hm : mv∈moves) :
      (s.memory mv.source).val+mv.table.val<2^w := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
    simpa only [hs i] using hf i
  have hsep : StableSources moves s.memory := by
    intro a ha b hb
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hb
    simpa only [hs i] using sep i j
  have hunique : (moves.map SymbolMove.destination).Nodup := by
    simpa only [moves,bufferMoves,List.map_ofFn,Function.comp_def] using List.nodup_ofFn.mpr unique
  refine ⟨?_,by simpa [moves,bufferMoves] using copy_symbols_cost moves s r⟩
  intro i
  let move : SymbolMove w := ⟨src i,dst i,table⟩
  have hi : move∈moves := List.mem_ofFn.mpr ⟨i,rfl⟩
  have he := copy_symbols_exact moves s hf' hsep hunique move hi
  have haddr : move.tableIndex s.memory (hf' move hi)=⟨sourceCode (buf i)+table.val,hf i⟩ :=
    Fin.ext (congrArg (· + table.val) (hs i))
  exact he.trans ((congrArg s.memory haddr).trans (ht i))

end AlteaLeanBridge
