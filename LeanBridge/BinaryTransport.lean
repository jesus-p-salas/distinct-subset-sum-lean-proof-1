import IndexedMachine
import UpstreamBoundary

/-! Binary transport at the multiword boundary. The arithmetic operand
buffers carry least-significant-bit-first bits with a length, with zero
represented by the empty buffer. Transport uses fixed symbol tables, so
it does not shift or rebuild an accumulating large integer. -/

namespace AlteaLeanBridge

open Turing Computability
open DistinctSums.Executable.BitRAM
open DistinctSums.Executable.BitRAM.Arithmetic

private theorem positive_buffer_bit (p : PosNum) (i : ℕ) :
    (encodePosNum p)[i]?.getD false=(p:ℕ).testBit i := by
  induction p generalizing i with
  | one => cases i <;> simp [encodePosNum,Nat.testBit_succ]
  | bit0 p ih =>
    have h : ((PosNum.bit0 p : PosNum):ℕ)=Nat.bit false (p:ℕ) := by
      rw [PosNum.cast_bit0, Nat.bit_val]
      simp only [Bool.toNat_false,Nat.add_zero]
      omega
    rw [h]
    cases i with
    | zero => simp [encodePosNum]
    | succ i =>
      have h₂ : Nat.bit false (p:ℕ)/2=(p:ℕ) := by rw [Nat.bit_val]; simp
      rw [Nat.testBit_succ,h₂]
      simpa [encodePosNum] using ih i
  | bit1 p ih =>
    have h : ((PosNum.bit1 p : PosNum):ℕ)=Nat.bit true (p:ℕ) := by
      rw [PosNum.cast_bit1, Nat.bit_val]
      simp only [Bool.toNat_true]
      omega
    rw [h]
    cases i with
    | zero => simp [encodePosNum]
    | succ i =>
      have h₂ : Nat.bit true (p:ℕ)/2=(p:ℕ) := by
        rw [Nat.bit_val]
        simp only [Bool.toNat_true]
        omega
      rw [Nat.testBit_succ,h₂]
      simpa [encodePosNum] using ih i

/-- A canonical binary buffer agrees with the natural-number operand at
every bit address, including the zero padding beyond the stored length. -/
theorem canonical_buffer_bit (v i : ℕ) :
    (encodeNat v)[i]?.getD false=v.testBit i := by
  have h (n : Num) : (encodeNum n)[i]?.getD false=(n:ℕ).testBit i := by
    cases n with
    | zero => simp [encodeNum]
    | pos n => exact positive_buffer_bit n i
  simpa only [encodeNat,Num.to_of_nat] using h (v:Num)

/-- Move one symbol from the input address in register 0 to the output
address in register 1. Register 3 holds the fixed conversion-table base.
The table address is that base plus the loaded symbol code. -/
def transferWord (w : ℕ) : Array (Instruction w) :=
  #[.load 2 0,.add 2 2 3,.load 2 2,.store 1 2]

theorem transfer_word_memory (w : ℕ) (s : State w) (start : s.pc=0)
    (fits : (s.memory (s.registers 0)).val+(s.registers 3).val<2^w)
    (addr : Word w) :
    let code : Word w := ⟨(s.memory (s.registers 0)).val+(s.registers 3).val,fits⟩
    (runWords (transferWord w) 4 s).value.memory addr=
      if addr=s.registers 1 then s.memory code else s.memory addr := by
  rcases s with ⟨pc,regs,mem⟩
  change pc=0 at start
  subst pc
  let address : Word w := ⟨((mem (regs 0)).val+(regs 3).val)%2^w,Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  have ha : address=(⟨(mem (regs 0)).val+(regs 3).val,fits⟩ : Word w) :=
    Fin.ext (Nat.mod_eq_of_lt fits)
  change (if addr=regs 1 then mem address else mem addr)=_
  rw [ha]

theorem transfer_words_cost (w : ℕ) (s : State w) (r : Tariff) :
    (runWords (transferWord w) 4 s).trace.cost r≤4*r.wordCost := by
  rw [Nat.mul_comm]
  exact run_words_cost _ _ _ _

namespace StackCells

/-- Copy a buffer onto a stack, with tagging and symbol encoding folded
into each copy. Copy right-to-left to place the low bit at the top. -/
def writeMapped {α β : Type} (mapSymbol : α → β) (base : StackCells β) :
    List α → StackCells β × ℕ
  | [] => (base,0)
  | x::xs =>
    let rest := writeMapped mapSymbol base xs
    (rest.1.push (mapSymbol x),rest.2+1)

theorem write_mapped_exact {α β : Type} (mapSymbol : α → β) {base : StackCells β}
    {tail : List β} (h : base.Represents tail) (xs : List α) :
    (writeMapped mapSymbol base xs).1.Represents (xs.map mapSymbol ++ tail) ∧
      (writeMapped mapSymbol base xs).2=xs.length := by
  induction xs with
  | nil => exact ⟨h,rfl⟩
  | cons x xs ih =>
    exact ⟨represents_push ih.1 (mapSymbol x),congrArg Nat.succ ih.2⟩

def readMapped {α β : Type} (mapSymbol : α → β) (s : StackCells α) : List β × ℕ :=
  let result := s.read
  (result.1.map mapSymbol,result.2)

theorem read_mapped_exact {α β : Type} (mapSymbol : α → β) {s : StackCells α}
    {xs : List α} (h : s.Represents xs) :
    readMapped mapSymbol s=(xs.map mapSymbol,xs.length) := by
  simp only [readMapped,read_exact h]

end StackCells

def loadBinary (m : TM2ComputableAux (Bool ⊕ Bool) Bool) (x y : List Bool) :
    IndexedCfg m.tm.Γ m.tm.Λ m.tm.σ × ℕ :=
  let right := StackCells.writeMapped (m.inputAlphabet.symm ∘ Sum.inr) StackCells.empty y
  let left := StackCells.writeMapped (m.inputAlphabet.symm ∘ Sum.inl) right.1 x
  (⟨some m.tm.main,m.tm.initialState,
    Function.update (fun _ => StackCells.empty) m.tm.k₀ left.1⟩, left.2+right.2)

def readBinary (m : TM2ComputableAux (Bool ⊕ Bool) Bool)
    (cfg : IndexedCfg m.tm.Γ m.tm.Λ m.tm.σ) : List Bool × ℕ :=
  StackCells.readMapped m.outputAlphabet (cfg.bank m.tm.k₁)

theorem load_binary_exact (m : TM2ComputableAux (Bool ⊕ Bool) Bool) (x y : List Bool) :
    let input := (x.map Sum.inl ++ y.map Sum.inr : List (Bool ⊕ Bool)).map m.inputAlphabet.symm
    (loadBinary m x y).1.Represents (initList m.tm input) ∧
    (loadBinary m x y).2=x.length+y.length := by
  obtain ⟨hR,cR⟩ := StackCells.write_mapped_exact
    (m.inputAlphabet.symm ∘ Sum.inr) StackCells.represents_empty y
  simp only [List.append_nil] at hR
  obtain ⟨hL,cL⟩ := StackCells.write_mapped_exact (m.inputAlphabet.symm ∘ Sum.inl) hR x
  refine ⟨⟨rfl,rfl,?_⟩,congrArg₂ Nat.add cL cR⟩
  intro j
  by_cases hj : j=m.tm.k₀
  · subst j
    simpa [loadBinary,initList,List.map_map] using hL
  · simpa [loadBinary,initList,hj] using (StackCells.represents_empty (α := m.tm.Γ j))

theorem read_binary_exact (m : TM2ComputableAux (Bool ⊕ Bool) Bool)
    (cfg : IndexedCfg m.tm.Γ m.tm.Λ m.tm.σ) (bitsOut : List Bool)
    (h : cfg.Represents (haltList m.tm (bitsOut.map m.outputAlphabet.symm))) :
    readBinary m cfg=(bitsOut,bitsOut.length) := by
  have hr : (cfg.bank m.tm.k₁).Represents (bitsOut.map m.outputAlphabet.symm) := by
    simpa [haltList] using h.2.2 m.tm.k₁
  rw [readBinary,StackCells.read_mapped_exact m.outputAlphabet hr]
  simp [List.map_map,Function.comp_def]

/-- On canonical binary buffers, use a numerical fuel bound derived
from their lengths. A count is returned for each of the three phases. -/
structure BinaryRun where
  output : List Bool
  ingress : ℕ
  commands : ℕ
  egress : ℕ

def runBinary (m : TM2ComputableAux (Bool ⊕ Bool) Bool) (C : ℕ) (x y : List Bool) : BinaryRun :=
  let loaded := loadBinary m x y
  let n := loaded.2
  let run := replay m.tm (C*((n+1)*bits n)) loaded.1
  let result := readBinary m run.1
  ⟨result.1,loaded.2,run.2,result.2⟩

theorem run_binary_exact (m : MulMachine upstreamCodec) (C : ℕ)
    (hC : ∀ n, m.time n≤C*((n+1)*bits n)) (x y : ℕ) :
    let result := runBinary m.toTM2ComputableAux C (encodeNat x) (encodeNat y)
    result.output=encodeNat (x*y) ∧
    result.ingress=(upstreamCodec.input (x,y)).length ∧
    result.commands≤(m.outputsFun (x,y)).steps*(commandBudget m.tm+1) ∧
    result.egress=(encodeNat (x*y)).length := by
  let input := (upstreamCodec.input (x,y)).map m.inputAlphabet.symm
  let output := (encodeNat (x*y)).map m.outputAlphabet.symm
  let loaded := loadBinary m.toTM2ComputableAux (encodeNat x) (encodeNat y)
  let n := (upstreamCodec.input (x,y)).length
  obtain ⟨hload,hn⟩ := load_binary_exact m.toTM2ComputableAux (encodeNat x) (encodeNat y)
  have hlen : loaded.2=n := by
    change loaded.2=((encodeNat x).map Sum.inl ++ (encodeNat y).map Sum.inr :
      List (Bool ⊕ Bool)).length
    simpa only [List.length_append,List.length_map] using hn
  have hp : (m.outputsFun (x,y)).steps≤C*((loaded.2+1)*bits loaded.2) := by
    rw [hlen]
    exact (m.outputsFun (x,y)).steps_le_m.trans (hC n)
  have hr : (fun s => Option.bind s m.tm.step)^[(m.outputsFun (x,y)).steps]
      (some (initList m.tm input))=some (haltList m.tm output) :=
    (m.outputsFun (x,y)).evals_in_steps
  obtain ⟨hex,hcount⟩ := replay_exact m.tm _ _ hp _ _ loaded.1 hload hr rfl
  have hread := read_binary_exact m.toTM2ComputableAux _ (encodeNat (x*y)) hex
  exact ⟨congrArg Prod.fst hread,hlen,hcount,congrArg Prod.snd hread⟩

/-- Each buffer move gets seven word instructions, including register
setup. Source commands and dispatches retain their own counted units. -/
def transportWords : ℕ := 7

/-- Collapse the measured phases into one tariff before multiplying by
the address-width charge. -/
noncomputable def measuredTariff (m : MulMachine upstreamCodec) : SimulationTariff :=
  ⟨commandBudget m.tm+1,transportWords,transportWords⟩

def binaryMultiplier (m : MulMachine upstreamCodec) (C : ℕ)
    (hC : ∀ n, m.time n≤C*((n+1)*bits n)) : Multiplier where
  run x y :=
    let result := runBinary m.toTM2ComputableAux C (encodeNat x) (encodeNat y)
    (decodeNat result.output,
      bits (max (Nat.size x) (Nat.size y))*
        (result.commands+transportWords*result.ingress+transportWords*result.egress))
  correct x y := by
    change decodeNat (runBinary m.toTM2ComputableAux C (encodeNat x) (encodeNat y)).output=x*y
    rw [show (runBinary m.toTM2ComputableAux C (encodeNat x) (encodeNat y)).output=encodeNat (x*y) from
      (run_binary_exact m C hC x y).1]
    exact decode_encodeNat _

theorem binary_multiplier_bounded (m : MulMachine upstreamCodec) (C : ℕ)
    (hC : ∀ n, m.time n≤C*((n+1)*bits n)) :
    (binaryMultiplier m C hC).Bounded (indexedTapeTariff (measuredTariff m) C) := by
  intro x y b hx hy
  have hb := indexed_tape_tariff_bound (measuredTariff m) m C
    (tape_tariff_bound upstreamLengths (measuredTariff m) m C hC) x y b hx hy
  apply le_trans ?_ hb
  obtain ⟨_,hi,hc,ho⟩ := run_binary_exact m C hC x y
  dsimp only [binaryMultiplier,indexedTapeMultiplier]
  rw [hi,ho,tape_multiplier_cost_exact]
  apply Nat.mul_le_mul_left
  change _≤(commandBudget m.tm+1)*(m.outputsFun (x,y)).steps+
    transportWords*(upstreamCodec.input (x,y)).length+transportWords*(encodeNat (x*y)).length
  simpa only [Nat.mul_comm (commandBudget m.tm+1)] using
    Nat.add_le_add_right
      (Nat.add_le_add_right hc (transportWords*(upstreamCodec.input (x,y)).length))
      (transportWords*(encodeNat (x*y)).length)

open DistinctSums DistinctSums.Executable

/-- The counted command-and-buffer executor fixes its own numerical
tariff. Newton division and the solver use the same measured backend. -/
theorem measured_binary_solver_exponent
    (statement : IntegerMultBounds.MathlibTM2.Statement)
    (W : ℕ) (hW : 1≤W) :
    ∃ (m : MulMachine upstreamCodec) (C : ℕ)
      (hC : ∀ n, m.time n≤C*((n+1)*bits n)),
      ∀ (weights : List ℤ) (target : ℤ)
        (distinct : Distinct (fun i : Fin weights.length => weights[i])),
        let B := 2*(draftAccounts weights target).2
        let M := indexedTapeTariff (measuredTariff m) C
        let d := widthBudget weights.length (primeMagnitudeBits weights)
        let a := reductionConstant (tapeCoefficient (measuredTariff m) C) 2*d^3
        (backend (binaryMultiplier m C hC)).Realizes (tariff W M) B ∧
        (tariff W M).FastThrough B a ∧
        ((runDraftRAM weights target).trace.cost (tariff W M):ℝ)≤
          (8*(W:ℝ))*
            ((6144*draftOverheadPolynomial weights.length (primeMagnitudeBits weights) a*
              ((weights.length:ℝ)+1)^2+12*(weights.length:ℝ)+262185)*
                (2:ℝ)^((432838/1000000:ℝ)*weights.length)) := by
  obtain ⟨κ,hκ,m,hm⟩ := statement
  obtain ⟨C,hC⟩ := uniform_step_tariff m.time κ hκ.le hm
  refine ⟨m,C,hC,?_⟩
  intro weights target distinct
  let r := measuredTariff m
  let M := indexedTapeTariff r C
  have hbound (b : ℕ) (hb : 0<b) : M b≤tapeCoefficient r C*(bits b)^2*b := by
    rw [show M b=bits b*tapeTariff r C b by rfl,tape_tariff_positive r C b hb]
    exact le_of_eq (by ring)
  have h := polynomial_allowance_fast_through weights target W M
    (tapeCoefficient r C) 2 distinct (fun b _ hb => hbound b hb)
  exact ⟨backend_realizes (binaryMultiplier m C hC) M (binary_multiplier_bounded m C hC)
    (indexed_tape_tariff_mono r C) W _,h,
    run_draft_ram_exponential weights target distinct (tariff W M) _ hW h⟩

end AlteaLeanBridge
