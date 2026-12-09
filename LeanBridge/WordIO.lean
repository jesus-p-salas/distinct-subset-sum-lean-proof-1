import WordMachine

/-! Word-instruction input and output loops for an allocated stack bank. -/

namespace AlteaLeanBridge

open Turing DistinctSums.Executable.BitRAM

def storeLiteral {w : ℕ} (address value : Word w) (s : State w) : Run (State w) :=
  runWords #[.const 0 address,.const 1 value,.store 0 1] 3 {s with pc := 0}

theorem store_literal_memory {w : ℕ} (address value : Word w) (s : State w) (a : Word w) :
    (storeLiteral address value s).value.memory a=
      if a=address then value else s.memory a := rfl

def bitWord (w : ℕ) (bit : Bool) : Word (w+1) := if bit then 1 else 0

/-- Flush the canonical output stream to its requested RAM addresses. -/
def writeBits (w : ℕ) : List (Word (w+1) × Bool) → State (w+1) → Run (State (w+1))
  | [], s => ⟨s,.empty⟩
  | (address,bit)::rest, s =>
    let write := storeLiteral address (bitWord w bit) s
    let tail := writeBits w rest write.value
    ⟨tail.value,write.trace thenᵣ tail.trace⟩

theorem write_bits_exact (w : ℕ) (cells : List (Word (w+1) × Bool))
    (unique : (cells.map Prod.fst).Nodup) (s : State (w+1)) (r : Tariff) :
    let out := writeBits w cells s
    (∀ p∈cells, out.value.memory p.1=bitWord w p.2) ∧
    (∀ a, a∉cells.map Prod.fst → out.value.memory a=s.memory a) ∧
    out.trace.cost r≤r.wordCost*(3*cells.length) := by
  induction cells generalizing s with
  | nil =>
    refine ⟨?_,fun _ _ => rfl,le_rfl⟩
    intro _ h
    cases h
  | cons p cells ih =>
    obtain ⟨address,bit⟩ := p
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp unique
    let write := storeLiteral address (bitWord w bit) s
    obtain ⟨hexact,houtside,hc⟩ := ih ht write.value
    refine ⟨?_,?_,?_⟩
    · intro p hp
      change (writeBits w cells write.value).value.memory p.1=_
      rcases List.mem_cons.mp hp with he|he
      · subst p
        rw [houtside _ hn]
        simp [write,store_literal_memory]
      · exact hexact p he
    · intro a ha
      have hfirst : a≠address := fun h => ha (h ▸ List.mem_cons_self)
      have hrest : a∉cells.map Prod.fst := fun h => ha (List.mem_cons_of_mem _ h)
      change (writeBits w cells write.value).value.memory a=_
      rw [houtside a hrest]
      change (storeLiteral address (bitWord w bit) s).value.memory a=_
      rw [store_literal_memory,ite_eq_right hfirst]
    · have hw := run_words_cost
          (#[.const 0 address,.const 1 (bitWord w bit),.store 0 1] : Array (Instruction (w+1)))
          r 3 {s with pc := 0}
      change write.trace.cost r+(writeBits w cells write.value).trace.cost r≤_
      rw [List.length_cons,Nat.mul_succ,Nat.mul_add,Nat.add_comm (r.wordCost*(3*cells.length))]
      exact Nat.add_le_add hw hc

def initPointers {K : Type} {w : ℕ} (layout : StackLayout K w) :
    List K → State (w+1) → Run (State (w+1))
  | [], s => ⟨s,.empty⟩
  | k::rest, s =>
    let write := storeLiteral (layout.slot k) (layout.base k) s
    let after := initPointers layout rest write.value
    ⟨after.value,write.trace thenᵣ after.trace⟩

theorem init_pointers_exact {K : Type} {w : ℕ} (layout : StackLayout K w)
    (keys : List K) (s : State (w+1)) (r : Tariff) :
    (∀ k∈keys, (initPointers layout keys s).value.memory (layout.slot k)=layout.base k) ∧
    (∀ a, (∀ k∈keys, a≠layout.slot k) → (initPointers layout keys s).value.memory a=s.memory a) ∧
    (initPointers layout keys s).trace.cost r≤r.wordCost*(3*keys.length) := by
  induction keys generalizing s with
  | nil =>
    refine ⟨?_,fun _ _ => rfl,le_rfl⟩
    intro _ h
    cases h
  | cons k keys ih =>
    let write := storeLiteral (layout.slot k) (layout.base k) s
    obtain ⟨he,houtside,hcost⟩ := ih write.value
    refine ⟨?_,?_,?_⟩
    · intro j hj
      change (initPointers layout keys write.value).value.memory (layout.slot j)=layout.base j
      by_cases ht : j∈keys
      · exact he j ht
      · have hkj : j=k := (List.mem_cons.mp hj).resolve_right ht
        subst j
        have distinct (x : K) (hx : x∈keys) : layout.slot k≠layout.slot x := by
          intro h
          have eq : k=x := layout.uniqueSlots h
          exact ht (eq.symm ▸ hx)
        rw [houtside _ distinct]
        simp [write,store_literal_memory]
    · intro a ha
      change (initPointers layout keys write.value).value.memory a=s.memory a
      rw [houtside _ (fun j hj => ha _ (List.mem_cons_of_mem _ hj))]
      change (storeLiteral _ _ s).value.memory a=_
      rw [store_literal_memory,ite_eq_right (ha _ List.mem_cons_self)]
    · have hw := run_words_cost (#[.const 0 (layout.slot k),.const 1 (layout.base k),.store 0 1] :
        Array (Instruction (w+1))) r 3 {s with pc := 0}
      change write.trace.cost r+(initPointers layout keys write.value).trace.cost r≤_
      rw [List.length_cons,Nat.mul_succ,Nat.mul_add,Nat.add_comm (r.wordCost*(3*keys.length))]
      exact Nat.add_le_add hw hcost

/-- Read a binary stream of symbols by pushing in reverse order. Tags
can be incorporated in `code`, as in the verified buffer conversion. -/
def pushInput {K : Type} {w : ℕ} {α : Type} (layout : StackLayout K w)
    (k : K) (code : α → Word (w+1)) : List α → State (w+1) → Run (State (w+1))
  | [], s => ⟨s,.empty⟩
  | x::xs, s =>
    let tail := pushInput layout k code xs s
    let pushed := runWords (pushSlot w (layout.slot k) (code x)) 7 {tail.value with pc := 0}
    ⟨pushed.value,tail.trace thenᵣ pushed.trace⟩

theorem push_input_exact {K : Type} [DecidableEq K] {w : ℕ} {Γ : K → Type}
    (layout : StackLayout K w) (k : K) (code : ∀ k, Γ k → Word (w+1))
    (input : List (Γ k)) (s : State (w+1)) (bank : ∀ j, StackCells (Γ j))
    (h : BankRep layout code s bank) (room : (bank k).depth+input.length<layout.capacity k)
    (r : Tariff) :
    let result := pushInput layout k (code k) input s
    let loaded := StackCells.writeMapped id (bank k) input
    BankRep layout code result.value (Function.update bank k loaded.1) ∧
    result.trace.cost r≤r.wordCost*(transportWords*input.length) := by
  induction input with
  | nil =>
    simpa only [pushInput,StackCells.writeMapped,Function.update_eq_self,List.length_nil,
      Nat.mul_zero,Trace.cost,le_rfl,and_true] using h
  | cons x xs ih =>
    let loaded := StackCells.writeMapped id (bank k) xs
    let tail := pushInput layout k (code k) xs s
    obtain ⟨hbank,hcost⟩ := ih (by simp only [List.length_cons] at room; omega)
    have depth (cells : StackCells (Γ k)) (ys : List (Γ k)) :
        (StackCells.writeMapped id cells ys).1.depth=cells.depth+ys.length := by
      induction ys with
      | nil => simp [StackCells.writeMapped]
      | cons y ys ih => simp [StackCells.writeMapped,StackCells.push,ih,Nat.add_assoc]
    have fit : ((Function.update bank k loaded.1) k).depth+1<layout.capacity k := by
      rw [Function.update_self,depth]
      simpa [Nat.add_assoc] using room
    have hpush := ram_push_bank layout code tail.value (Function.update bank k loaded.1) hbank k x fit
    have hword := push_slot_cost w (layout.slot k) (code k x) {tail.value with pc := 0} r
    refine ⟨?_,?_⟩
    · simpa only [pushInput,StackCells.writeMapped,Function.update_self,Function.update_idem,
        id_eq] using hpush
    · change tail.trace.cost r+_≤r.wordCost*(transportWords*(xs.length+1))
      rw [Nat.mul_succ,Nat.mul_add]
      exact Nat.add_le_add hcost hword

/-- Load a source bit, translate its code using a fixed tag table, and
push the translated word through the stack's pointer slot. -/
def pushFromBuffer (w : ℕ) (slot source table : Word (w+1)) (s : State (w+1)) :
    Run (State (w+1)) :=
  runWords #[.const 5 slot,.load 0 5,.const 1 source,.load 1 1,
    .const 2 table,.add 1 1 2,.load 1 1,
    .const 2 ⟨1,Nat.one_lt_two_pow (by omega)⟩,.store 0 1,.add 0 0 2,.store 5 0]
    11 {s with pc := 0}

/-- The physical load, tag conversion and push give exactly the same
memory as the corresponding typed input push, at eleven instructions. -/
theorem push_from_buffer_exact (w : ℕ) (slot source table : Word (w+1)) (s : State (w+1))
    (fitsTag : (s.memory source).val+table.val<2^(w+1)) (r : Tariff) :
    let code : Word (w+1) := ⟨(s.memory source).val+table.val,fitsTag⟩
    let literal := runWords (pushSlot w slot (s.memory code)) 7 {s with pc := 0}
    let buffer := pushFromBuffer w slot source table s
    buffer.value.memory=literal.value.memory ∧ buffer.trace.cost r≤r.wordCost*11 := by
  let idx : Word (w+1) :=
    ⟨((s.memory source).val+table.val)%2^(w+1),Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  have eq : idx=(⟨(s.memory source).val+table.val,fitsTag⟩ : Word (w+1)) :=
    Fin.ext (Nat.mod_eq_of_lt fitsTag)
  refine ⟨?_,run_words_cost _ _ _ _⟩
  let next : Word (w+1) :=
    ⟨((s.memory slot).val+1)%2^(w+1),Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  change (fun a => if a=slot then next else if a=s.memory slot then s.memory idx else s.memory a)=_
  rw [eq]
  rfl

structure InputCell (w : ℕ) where
  source : Word (w+1)
  table : Word (w+1)

def loadInputCells (w : ℕ) (slot : Word (w+1)) :
    List (InputCell w) → State (w+1) → Run (State (w+1))
  | [], s => ⟨s,.empty⟩
  | cell::cells, s =>
    let tail := loadInputCells w slot cells s
    let pushed := pushFromBuffer w slot cell.source cell.table tail.value
    ⟨pushed.value,tail.trace thenᵣ pushed.trace⟩

/-- External input cells and tag table cells stay outside the input
stack and its pointer slot. The copy can therefore use the original
buffers on every iteration. -/
def SeparateInput {K : Type} {w : ℕ} (layout : StackLayout K w) (k : K)
    (a : Word (w+1)) : Prop :=
  a≠layout.slot k ∧
    (a.val<(layout.base k).val ∨ (layout.base k).val+layout.capacity k≤a.val)

theorem load_input_cells_exact {K : Type} [DecidableEq K] {w : ℕ} {Γ : K → Type}
    (layout : StackLayout K w) (k : K) (code : ∀ k, Γ k → Word (w+1))
    (pairs : List (InputCell w × Γ k)) (s : State (w+1)) (bank : ∀ j, StackCells (Γ j))
    (hb : BankRep layout code s bank) (room : (bank k).depth+pairs.length<layout.capacity k)
    (tag : ∀ p∈pairs, ∃ h : (s.memory p.1.source).val+p.1.table.val<2^(w+1),
      s.memory ⟨(s.memory p.1.source).val+p.1.table.val,h⟩=code k p.2 ∧
        SeparateInput layout k p.1.source ∧
        SeparateInput layout k ⟨(s.memory p.1.source).val+p.1.table.val,h⟩)
    (r : Tariff) :
    let output := loadInputCells w (layout.slot k) (pairs.map Prod.fst) s
    let loaded := (StackCells.writeMapped id (bank k) (pairs.map Prod.snd)).1
    BankRep layout code output.value (Function.update bank k loaded) ∧
      (∀ a, SeparateInput layout k a → output.value.memory a=s.memory a) ∧
      output.trace.cost r≤r.wordCost*(11*pairs.length) := by
  induction pairs with
  | nil =>
    exact ⟨by simpa only [List.map_nil,loadInputCells,StackCells.writeMapped,
      Function.update_eq_self] using hb,fun _ _ => rfl,le_rfl⟩
  | cons p pairs ih =>
    let loaded := (StackCells.writeMapped id (bank k) (pairs.map Prod.snd)).1
    let updated := Function.update bank k loaded
    let tail := loadInputCells w (layout.slot k) (pairs.map Prod.fst) s
    have len (xs : List (Γ k)) :
        (StackCells.writeMapped id (bank k) xs).1.depth=(bank k).depth+xs.length := by
      induction xs with
      | nil => simp [StackCells.writeMapped]
      | cons x xs ih => simp [StackCells.writeMapped,StackCells.push,ih,Nat.add_assoc]
    have hroom : (bank k).depth+pairs.length<layout.capacity k := by
      simp only [List.length_cons] at room
      omega
    obtain ⟨hb',preserve,hc⟩ := ih hroom (fun a ha => tag a (List.mem_cons_of_mem _ ha))
    obtain ⟨fit,hcode,hsrc,htable⟩ := tag p List.mem_cons_self
    have hsource : tail.value.memory p.1.source=s.memory p.1.source :=
      preserve p.1.source hsrc
    have fit' : (tail.value.memory p.1.source).val+p.1.table.val<2^(w+1) := hsource ▸ fit
    let addr : Word (w+1) := ⟨(s.memory p.1.source).val+p.1.table.val,fit⟩
    have addrEq : (⟨(tail.value.memory p.1.source).val+p.1.table.val,fit'⟩ : Word (w+1))=addr :=
      Fin.ext (congrArg (fun x : Word (w+1) => x.val+p.1.table.val) hsource)
    have htable' : tail.value.memory addr=code k p.2 :=
      (preserve addr htable).trans hcode
    obtain ⟨hm,hw⟩ := push_from_buffer_exact w (layout.slot k) p.1.source p.1.table tail.value fit' r
    rw [addrEq,htable'] at hm
    have fitPush : (updated k).depth+1<layout.capacity k := by
      dsimp only [updated,loaded]
      rw [Function.update_self,len,List.length_map]
      simpa [Nat.add_assoc] using room
    have hrep := ram_push_bank layout code tail.value updated hb' k p.2 fitPush
    refine ⟨?_,?_,?_⟩
    · change BankRep layout code (pushFromBuffer w (layout.slot k) p.1.source p.1.table
        tail.value).value (Function.update bank k (loaded.push p.2))
      unfold BankRep
      rw [hm]
      simpa only [BankRep,updated,Function.update_self,Function.update_idem] using hrep
    · intro a ha
      have ptr : (tail.value.memory (layout.slot k)).val=(layout.base k).val+(updated k).depth :=
        (hb' k).2.1
      have hfit : (tail.value.memory (layout.slot k)).val+1<2^(w+1) := by
        have edge := layout.fits k
        omega
      have hne : a≠tail.value.memory (layout.slot k) := by
        intro eq
        have val := congrArg Fin.val eq
        rcases ha.2 with hl|hr <;> omega
      change (pushFromBuffer w (layout.slot k) p.1.source p.1.table tail.value).value.memory a=s.memory a
      rw [congrFun hm a, push_slot_memory w (layout.slot k) (code k p.2)
        {tail.value with pc := 0} rfl hfit,ite_eq_right ha.1,ite_eq_right hne]
      exact preserve a ha
    · change tail.trace.cost r+_≤r.wordCost*(11*(pairs.length+1))
      rw [Nat.mul_succ,Nat.mul_add]
      exact Nat.add_le_add hc hw

def stackLength {K : Type} {w : ℕ} (layout : StackLayout K w) (k : K)
    (s : State (w+1)) : Run (State (w+1)) :=
  runWords #[.const 5 (layout.slot k),.load 0 5,.const 4 (layout.base k),.sub 0 0 4]
    4 {s with pc := 0}

theorem stack_length_exact {K : Type} {w : ℕ} {Γ : K → Type}
    (layout : StackLayout K w) (code : ∀ k, Γ k → Word (w+1))
    (s : State (w+1)) (bank : ∀ k, StackCells (Γ k))
    (h : BankRep layout code s bank) (k : K) :
    ((stackLength layout k s).value.registers 0).val=(bank k).depth ∧
      (stackLength layout k s).value.memory=s.memory := by
  have hptr := (h k).2.1
  change (((s.memory (layout.slot k)).val+2^(w+1)-(layout.base k).val)%2^(w+1)=
    (bank k).depth) ∧ _
  have fit := (layout.fits k)
  have room := (h k).1
  rw [show (s.memory (layout.slot k)).val+2^(w+1)-(layout.base k).val=
    (bank k).depth+2^(w+1) by omega]
  rw [Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl,rfl⟩

/-- Pop precisely the reported number of words. The fixed conversion
table translates the read code to the stored binary output symbol. -/
def popOutput {K : Type} {w : ℕ} {Γ : K → Type} {β : Type}
    (layout : StackLayout K w) (symbols : HeadTable Γ w) (k : K) (decode : Γ k → β) :
    ℕ → State (w+1) → Run (List β × State (w+1))
  | 0, s => ⟨([],s),.empty⟩
  | n+1, s =>
    let popped := accessSlot w true (layout.slot k) (layout.base k) s
    let key := copyToKey w popped.value
    let converted := selectLabel w key.value
      ((symbols.cases k).map (fun x => (symbols.code k x,x.map decode)))
    let rest := popOutput layout symbols k decode n popped.value
    let output := match converted.value with
      | some (some bit) => bit::rest.value.1
      | _ => rest.value.1
    ⟨(output,rest.value.2),popped.trace thenᵣ key.trace thenᵣ converted.trace thenᵣ rest.trace⟩

theorem pop_output_exact {K : Type} [DecidableEq K] {w : ℕ} {Γ : K → Type} {β : Type}
    (layout : StackLayout K w) (symbols : HeadTable Γ w) (k : K) (decode : Γ k → β)
    (xs : List (Γ k)) (s : State (w+1)) (bank : ∀ k, StackCells (Γ k))
    (hb : BankRep layout symbols.cellCode s bank) (hs : (bank k).Represents xs)
    (r : Tariff) :
    let out := popOutput layout symbols k decode xs.length s
    out.value.1=xs.map decode ∧ out.trace.cost r≤r.wordCost*(symbols.commandWords*xs.length) := by
  induction xs generalizing s bank with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons x xs ih =>
    let popped := accessSlot w true (layout.slot k) (layout.base k) s
    let key := copyToKey w popped.value
    obtain ⟨hp,hval⟩ := ram_read_bank layout symbols.cellCode s bank hb k true (x::xs) hs
    have hcode : key.value.registers 0=symbols.code k (some x) :=
      (copy_to_key_exact w popped.value).1.trans hval
    obtain ⟨hselect,hcount⟩ := select_coded_label w key.value (symbols.cases k) (symbols.code k)
      (symbols.injective k) (fun x => x.map decode) (some x) (symbols.complete k _) hcode r
    have htail : ((Function.update bank k ((bank k).pop)) k).Represents xs := by
      rw [Function.update_self]
      exact StackCells.represents_pop hs
    obtain ⟨he,hc⟩ := ih popped.value _ hp htail
    refine ⟨?_,?_⟩
    · simp only [List.length_cons,popOutput]
      change (match (selectLabel w key.value (List.map (fun x => (symbols.code k x,x.map decode))
        (symbols.cases k))).value with
        | some (some b) => b::(popOutput layout symbols k decode xs.length popped.value).value.1
        | _ => (popOutput layout symbols k decode xs.length popped.value).value.1)=_
      rw [hselect]
      exact congrArg (decode x :: ·) he
    · have hp' := access_slot_cost w true (layout.slot k) (layout.base k) s r
      have hk := run_words_cost (#[.const 2 0,.add 0 1 2] :
        Array (Instruction (w+1))) r 2 {popped.value with pc := 0}
      have hsel := hcount.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 3 (symbols.bounded k)))
      have h := Nat.add_le_add hp' (Nat.add_le_add hk (Nat.add_le_add hsel hc))
      change popped.trace.cost r+(key.trace.cost r+
        ((selectLabel w key.value ((symbols.cases k).map
          (fun x => (symbols.code k x,x.map decode)))).trace.cost r+
          (popOutput layout symbols k decode xs.length popped.value).trace.cost r))≤_
      refine h.trans_eq ?_
      rw [List.length_cons,Nat.mul_succ]
      unfold HeadTable.commandWords
      ring

def readOutput {K : Type} {w : ℕ} {Γ : K → Type} {β : Type}
    (layout : StackLayout K w) (symbols : HeadTable Γ w) (k : K) (decode : Γ k → β)
    (s : State (w+1)) : Run (List β) :=
  let length := stackLength layout k s
  let data := popOutput layout symbols k decode (length.value.registers 0).val length.value
  ⟨data.value.1,length.trace thenᵣ data.trace⟩

theorem read_output_words_exact {K : Type} [DecidableEq K] {w : ℕ} {Γ : K → Type} {β : Type}
    (layout : StackLayout K w) (symbols : HeadTable Γ w) (k : K) (decode : Γ k → β)
    (xs : List (Γ k)) (s : State (w+1)) (bank : ∀ k, StackCells (Γ k))
    (hb : BankRep layout symbols.cellCode s bank) (hs : (bank k).Represents xs)
    (r : Tariff) :
    let out := readOutput layout symbols k decode s
    out.value=xs.map decode ∧ out.trace.cost r≤r.wordCost*(4+symbols.commandWords*xs.length) := by
  let length := stackLength layout k s
  obtain ⟨hl,hm⟩ := stack_length_exact layout symbols.cellCode s bank hb k
  have he : (length.value.registers 0).val=xs.length :=
    hl.trans (StackCells.represented_depth hs)
  have hb' : BankRep layout symbols.cellCode length.value bank := by
    unfold BankRep at hb ⊢
    intro j
    simpa only [length,hm] using hb j
  obtain ⟨ho,hc⟩ := pop_output_exact layout symbols k decode xs length.value bank hb' hs r
  simp only [readOutput,Trace.cost]
  rw [show ((stackLength layout k s).value.registers 0).val=xs.length from he]
  refine ⟨ho,?_⟩
  rw [Nat.mul_add]
  exact Nat.add_le_add (run_words_cost _ _ _ _) hc

def readOutputInto {K : Type} {w : ℕ} {Γ : K → Type}
    (layout : StackLayout K w) (symbols : HeadTable Γ w) (k : K) (decode : Γ k → Bool)
    (addresses : List (Word (w+1))) (s : State (w+1)) : Run (State (w+1)) :=
  let length := stackLength layout k s
  let data := popOutput layout symbols k decode (length.value.registers 0).val length.value
  let flush := writeBits w (addresses.zip data.value.1) data.value.2
  ⟨flush.value,length.trace thenᵣ data.trace thenᵣ flush.trace⟩

theorem read_output_into_exact {K : Type} [DecidableEq K] {w : ℕ} {Γ : K → Type}
    (layout : StackLayout K w) (symbols : HeadTable Γ w) (k : K) (decode : Γ k → Bool)
    (addresses : List (Word (w+1))) (unique : addresses.Nodup)
    (xs : List (Γ k)) (len : addresses.length=xs.length)
    (s : State (w+1)) (bank : ∀ k, StackCells (Γ k)) (hb : BankRep layout symbols.cellCode s bank)
    (hs : (bank k).Represents xs) (r : Tariff) :
    let out := readOutputInto layout symbols k decode addresses s
    (∀ p∈addresses.zip (xs.map decode), out.value.memory p.1=bitWord w p.2) ∧
    out.trace.cost r≤r.wordCost*(4+(symbols.commandWords+3)*xs.length) := by
  let length := stackLength layout k s
  obtain ⟨hl,hm⟩ := stack_length_exact layout symbols.cellCode s bank hb k
  have he : (length.value.registers 0).val=xs.length :=
    hl.trans (StackCells.represented_depth hs)
  have hb' : BankRep layout symbols.cellCode length.value bank := by
    unfold BankRep at hb ⊢
    intro j
    simpa only [length,hm] using hb j
  let data := popOutput layout symbols k decode xs.length length.value
  obtain ⟨hout,hc⟩ := pop_output_exact layout symbols k decode xs length.value bank hb' hs r
  let bits := addresses.zip (xs.map decode)
  have hbits (as : List (Word (w+1))) (bs : List Bool) (size : as.length=bs.length) :
      (as.zip bs).map Prod.fst=as := by
    induction as generalizing bs with
    | nil => rfl
    | cons a as ih =>
      cases bs with
      | nil => simp at size
      | cons b bs =>
        simp only [List.zip_cons_cons,List.map_cons]
        rw [ih bs (Nat.succ.inj size)]
  have cols : bits.map Prod.fst=addresses := hbits _ _ (by simpa only [List.length_map] using len)
  obtain ⟨hwrite,_,hflush⟩ := write_bits_exact w bits (cols ▸ unique) data.value.2 r
  simp only [readOutputInto,Trace.cost]
  rw [show ((stackLength layout k s).value.registers 0).val=xs.length from he]
  change _ ∧ length.trace.cost r+(data.trace.cost r+
    (writeBits w (addresses.zip data.value.1) data.value.2).trace.cost r)≤_
  change data.value.1=xs.map decode at hout
  rw [hout]
  refine ⟨?_,?_⟩
  · simpa only [data,length,hout] using hwrite
  · have hfirst : length.trace.cost r≤r.wordCost*4 := run_words_cost _ _ _ _
    have hlen : bits.length=xs.length := by
      simpa only [List.length_map,len] using congrArg List.length cols
    rw [hlen] at hflush
    have total := Nat.add_le_add hfirst (Nat.add_le_add hc hflush)
    refine total.trans_eq ?_
    ring

open DistinctSums.Executable.BitRAM.Arithmetic

/-- Compose pointer initialization, tagged input pushes, the compiled
machine and output decoding into an actual word-block trace. -/
def runWordIO (m : FinTM2) {w : ℕ} (layout : StackLayout m.K w)
    (symbols : HeadTable m.Γ w) (control : ControlTable m.Λ m.σ w)
    (keys : List m.K) (input : List (m.Γ m.k₀)) (decode : m.Γ m.k₁ → Bool)
    (C : ℕ) (initial : State (w+1)) : Run (List Bool) :=
  let init := initPointers layout keys initial
  let loaded := pushInput layout m.k₀ (symbols.cellCode m.k₀) input init.value
  let fuel := C*((input.length+1)*bits input.length)
  let run := runCompiled m layout symbols control fuel (some m.main,m.initialState) loaded.value
  let read := readOutput layout symbols m.k₁ decode run.value.2
  ⟨read.value,init.trace thenᵣ loaded.trace thenᵣ run.trace thenᵣ read.trace⟩

theorem run_word_io_exact (m : FinTM2) {w : ℕ} (layout : StackLayout m.K w)
    (symbols : HeadTable m.Γ w) (control : ControlTable m.Λ m.σ w)
    (keys : List m.K) (complete : ∀ k, k∈keys) (input : List (m.Γ m.k₀))
    (decode : m.Γ m.k₁ → Bool) (b C n : ℕ) (hb : 0<b) (hin : input.length≤2*b)
    (room : ∀ k, layout.capacity k=2^(2*bits b+bits (2+6*(C+1)*commandBudget m)))
    (inputRoom : input.length<layout.capacity m.k₀)
    (finish : m.Cfg) (h : (fun z => Option.bind z m.step)^[n] (some (initList m input))=some finish)
    (halt : finish.l=none) (bound : n≤C*((input.length+1)*bits input.length))
    (initial : State (w+1)) (r : Tariff) :
    let result := runWordIO m layout symbols control keys input decode C initial
    result.value=(finish.stk m.k₁).map decode ∧
      result.trace.cost r≤r.wordCost*(3*keys.length+transportWords*input.length+
        n*stepWords m symbols control+(4+symbols.commandWords*(finish.stk m.k₁).length)) := by
  let init := initPointers layout keys initial
  let loaded := pushInput layout m.k₀ (symbols.cellCode m.k₀) input init.value
  let run := runCompiled m layout symbols control (C*((input.length+1)*bits input.length))
    (some m.main,m.initialState) loaded.value
  obtain ⟨hp,_,hi⟩ := init_pointers_exact layout keys initial r
  let empty : ∀ k, StackCells (m.Γ k) := fun _ => StackCells.empty
  have he : BankRep layout symbols.cellCode init.value empty := by
    intro k
    have hpositive : 0<layout.capacity k := by rw [room]; exact Nat.two_pow_pos _
    refine ⟨hpositive,?_,?_⟩
    · change (init.value.memory (layout.slot k)).val=(layout.base k).val+0
      rw [hp k (complete k)]
      exact (Nat.add_zero _).symm
    · intro i a x ht
      exact False.elim (Nat.not_lt_zero i ht)
  obtain ⟨hload,hloadCost⟩ := push_input_exact layout m.k₀ symbols.cellCode input init.value empty he
    (by simpa only [empty,StackCells.empty,Nat.zero_add] using inputRoom) r
  let data := (StackCells.writeMapped id (empty m.k₀) input).1
  let stack := Function.update empty m.k₀ data
  have hrep : ∀ k, (stack k).Represents ((initList m input).stk k) := by
    intro k
    by_cases eq : k=m.k₀
    · subst k
      have hx := (StackCells.write_mapped_exact id (StackCells.represents_empty
        (α:=m.Γ m.k₀)) input).1
      simpa [stack,data,empty,initList] using hx
    · simpa [stack,empty,initList,eq] using
        (StackCells.represents_empty (α:=m.Γ k))
  obtain ⟨_,⟨next,hnext,hnextRep⟩,hr⟩ :=
    run_allocated_exact m layout symbols control input b C n hb hin room finish h halt bound
      loaded.value stack hload hrep r
  obtain ⟨hout,hc⟩ := read_output_words_exact layout symbols m.k₁ decode _ run.value.2
    next hnext (hnextRep m.k₁) r
  refine ⟨hout,?_⟩
  have total := Nat.add_le_add hi (Nat.add_le_add hloadCost (Nat.add_le_add hr hc))
  simpa only [runWordIO,Trace.cost,Nat.mul_add,Nat.add_assoc,init,loaded,run] using total

/-- Run the same word blocks with real source words and tag tables in
RAM. The typed values in the specification are not runtime arguments. -/
private def runWordBufferCore (m : FinTM2) {w : ℕ} (layout : StackLayout m.K w)
    (symbols : HeadTable m.Γ w) (control : ControlTable m.Λ m.σ w)
    (keys : List m.K) (input : List (InputCell w))
    (C : ℕ) (initial : State (w+1)) : Run (State (w+1)) :=
  let init := initPointers layout keys initial
  let loaded := loadInputCells w (layout.slot m.k₀) input init.value
  let fuel := C*((input.length+1)*bits input.length)
  let run := runCompiled m layout symbols control fuel (some m.main,m.initialState) loaded.value
  ⟨run.value.2,init.trace thenᵣ loaded.trace thenᵣ run.trace⟩

def runWordFromBuffer (m : FinTM2) {w : ℕ} (layout : StackLayout m.K w)
    (symbols : HeadTable m.Γ w) (control : ControlTable m.Λ m.σ w)
    (keys : List m.K) (input : List (InputCell w)) (decode : m.Γ m.k₁ → Bool)
    (C : ℕ) (initial : State (w+1)) : Run (List Bool) :=
  let core := runWordBufferCore m layout symbols control keys input C initial
  let read := readOutput layout symbols m.k₁ decode core.value
  ⟨read.value,core.trace thenᵣ read.trace⟩

def runWordBuffers (m : FinTM2) {w : ℕ} (layout : StackLayout m.K w)
    (symbols : HeadTable m.Γ w) (control : ControlTable m.Λ m.σ w)
    (keys : List m.K) (input : List (InputCell w)) (decode : m.Γ m.k₁ → Bool)
    (output : List (Word (w+1))) (C : ℕ) (initial : State (w+1)) : Run (State (w+1)) :=
  let core := runWordBufferCore m layout symbols control keys input C initial
  let read := readOutputInto layout symbols m.k₁ decode output core.value
  ⟨read.value,core.trace thenᵣ read.trace⟩

theorem run_word_from_buffer_exact (m : FinTM2) {w : ℕ} (layout : StackLayout m.K w)
    (symbols : HeadTable m.Γ w) (control : ControlTable m.Λ m.σ w)
    (keys : List m.K) (complete : ∀ k, k∈keys)
    (pairs : List (InputCell w × m.Γ m.k₀)) (decode : m.Γ m.k₁ → Bool)
    (b C n : ℕ) (hb : 0<b) (hin : pairs.length≤2*b)
    (room : ∀ k, layout.capacity k=2^(2*bits b+bits (2+6*(C+1)*commandBudget m)))
    (inputRoom : pairs.length<layout.capacity m.k₀)
    (finish : m.Cfg) (h : (fun z => Option.bind z m.step)^[n]
      (some (initList m (pairs.map Prod.snd)))=some finish)
    (halt : finish.l=none) (bound : n≤C*((pairs.length+1)*bits pairs.length))
    (initial : State (w+1)) (r : Tariff)
    (tag : ∀ p∈pairs, ∃ h : (initial.memory p.1.source).val+p.1.table.val<2^(w+1),
      let t : Word (w+1) := ⟨(initial.memory p.1.source).val+p.1.table.val,h⟩
      initial.memory t=symbols.cellCode m.k₀ p.2 ∧
        SeparateInput layout m.k₀ p.1.source ∧ SeparateInput layout m.k₀ t ∧
        ∀ k, p.1.source≠layout.slot k ∧ t≠layout.slot k) :
    let result := runWordFromBuffer m layout symbols control keys (pairs.map Prod.fst) decode C initial
    result.value=(finish.stk m.k₁).map decode ∧
    result.trace.cost r≤r.wordCost*(3*keys.length+11*pairs.length+
      n*stepWords m symbols control+(4+symbols.commandWords*(finish.stk m.k₁).length)) ∧
    ∀ (output : List (Word (w+1))), output.Nodup → output.length=(finish.stk m.k₁).length →
      let store := runWordBuffers m layout symbols control keys (pairs.map Prod.fst) decode output C initial
      (∀ p∈output.zip ((finish.stk m.k₁).map decode), store.value.memory p.1=bitWord w p.2) ∧
      store.trace.cost r≤r.wordCost*(3*keys.length+11*pairs.length+
        n*stepWords m symbols control+(4+(symbols.commandWords+3)*(finish.stk m.k₁).length)) := by
  let init := initPointers layout keys initial
  let loaded := loadInputCells w (layout.slot m.k₀) (pairs.map Prod.fst) init.value
  let fuel := C*((pairs.length+1)*bits pairs.length)
  let run := runCompiled m layout symbols control fuel (some m.main,m.initialState) loaded.value
  obtain ⟨hp,hframe,hi⟩ := init_pointers_exact layout keys initial r
  let empty : ∀ k, StackCells (m.Γ k) := fun _ => StackCells.empty
  have he : BankRep layout symbols.cellCode init.value empty := by
    intro k
    have hpos : 0<layout.capacity k := by rw [room]; exact Nat.two_pow_pos _
    refine ⟨hpos,?_,?_⟩
    · change (init.value.memory (layout.slot k)).val=(layout.base k).val+0
      rw [hp k (complete k)]
      exact (Nat.add_zero _).symm
    · intro i a x h
      exact False.elim (Nat.not_lt_zero i h)
  have initialized : ∀ p∈pairs, ∃ h : (init.value.memory p.1.source).val+p.1.table.val<2^(w+1),
      init.value.memory ⟨(init.value.memory p.1.source).val+p.1.table.val,h⟩=
        symbols.cellCode m.k₀ p.2 ∧ SeparateInput layout m.k₀ p.1.source ∧
          SeparateInput layout m.k₀ ⟨(init.value.memory p.1.source).val+p.1.table.val,h⟩ := by
    intro p hp
    obtain ⟨hfit,hval,hsource,hsep,hslots⟩ := tag p hp
    have hs : init.value.memory p.1.source=initial.memory p.1.source :=
      hframe _ (fun k _ => (hslots k).1)
    have hf : (init.value.memory p.1.source).val+p.1.table.val<2^(w+1) := hs ▸ hfit
    refine ⟨hf,?_,hsource,?_⟩
    · have e : (⟨(init.value.memory p.1.source).val+p.1.table.val,hf⟩ : Word (w+1))=
          ⟨(initial.memory p.1.source).val+p.1.table.val,hfit⟩ :=
        Fin.ext (congrArg (fun x : Word (w+1) => x.val+p.1.table.val) hs)
      rw [e]
      exact (hframe _ (fun k _ => (hslots k).2)).trans hval
    · simpa only [hs] using hsep
  obtain ⟨hload,_,hl⟩ := load_input_cells_exact layout m.k₀ symbols.cellCode pairs init.value
    empty he (by simpa only [empty,StackCells.empty,Nat.zero_add] using inputRoom) initialized r
  let input := pairs.map Prod.snd
  let stk := Function.update empty m.k₀ (StackCells.writeMapped id (empty m.k₀) input).1
  have hrep : ∀ k, (stk k).Represents ((initList m input).stk k) := by
    intro k
    by_cases eq : k=m.k₀
    · subst k
      have h := (StackCells.write_mapped_exact id (StackCells.represents_empty
        (α:=m.Γ m.k₀)) input).1
      simpa [stk,empty,initList] using h
    · simpa [stk,empty,initList,eq] using (StackCells.represents_empty (α:=m.Γ k))
  obtain ⟨_,⟨next,hnext,hnextRep⟩,hr⟩ :=
    run_allocated_exact m layout symbols control input b C n hb
      (by simpa only [input,List.length_map] using hin) room finish h halt
      (by simpa only [input,List.length_map] using bound) loaded.value stk hload hrep r
  simp only [input,List.length_map] at hr
  have hbank : BankRep layout symbols.cellCode run.value.2 next := by
    simpa only [input,List.length_map,run,fuel] using hnext
  obtain ⟨ho,hc⟩ := read_output_words_exact layout symbols m.k₁ decode _ run.value.2
    next hbank (hnextRep m.k₁) r
  refine ⟨by simpa only [runWordFromBuffer,runWordBufferCore,run,fuel,init,loaded,List.length_map]
    using ho,?_,?_⟩
  have total := Nat.add_le_add hi (Nat.add_le_add hl (Nat.add_le_add hr hc))
  · simpa only [runWordFromBuffer,runWordBufferCore,Trace.cost,Nat.mul_add,Nat.add_assoc,
      run,fuel,init,loaded,List.length_map] using total
  · intro output unique len
    obtain ⟨hstore,hstoredCost⟩ := read_output_into_exact layout symbols m.k₁ decode output unique
      _ len run.value.2 next hbank (hnextRep m.k₁) r
    have count := Nat.add_le_add hi (Nat.add_le_add hl (Nat.add_le_add hr hstoredCost))
    exact ⟨by simpa only [runWordBuffers,runWordBufferCore,run,fuel,init,loaded,List.length_map]
      using hstore, by simpa only [runWordBuffers,runWordBufferCore,Trace.cost,Nat.mul_add,Nat.add_assoc,
        run,fuel,init,loaded,List.length_map] using count⟩

end AlteaLeanBridge
