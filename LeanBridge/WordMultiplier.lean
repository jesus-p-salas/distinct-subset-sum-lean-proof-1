import WordIO

/-! Instantiate the word compiler on the upstream multiplication codec.
The compilation data are chosen once for a fixed machine. Its input and
output values are interpreted as canonical LSBF buffers. -/

namespace AlteaLeanBridge

open Turing Computability
open DistinctSums DistinctSums.Executable DistinctSums.Executable.BitRAM
open DistinctSums.Executable.BitRAM.Arithmetic

noncomputable def bitWordTariff (width : ℕ) : Tariff :=
  ⟨width,fun _ => 0,fun _ => 0⟩

noncomputable def allStacks (m : FinTM2) : List m.K :=
  let _ : Fintype m.K := m.kFin
  Finset.univ.toList

theorem all_stacks_complete (m : FinTM2) (k : m.K) : k∈allStacks m := by
  let _ : Fintype m.K := m.kFin
  exact Finset.mem_toList.mpr (Finset.mem_univ _)

def wordMulInput (m : MulMachine upstreamCodec) (x y : ℕ) :
    List ((finiteMachine m.tm).Γ (finiteMachine m.tm).k₀) :=
  liftInput m.tm ((upstreamCodec.input (x,y)).map m.inputAlphabet.symm)

theorem word_mul_input_length (m : MulMachine upstreamCodec) (x y : ℕ) :
    (wordMulInput m x y).length=(upstreamCodec.input (x,y)).length := by
  simp only [wordMulInput,liftInput,List.length_map,List.length_attach]

theorem finite_mul_execution (m : MulMachine upstreamCodec) (x y : ℕ) :
    ∃ finish : (finiteMachine m.tm).Cfg,
      (fun z => Option.bind z (finiteMachine m.tm).step)^[(m.outputsFun (x,y)).steps]
        (some (initList (finiteMachine m.tm) (wordMulInput m x y)))=some finish ∧
      finish.l=none ∧
      (finish.stk m.tm.k₁).map (fun x => m.outputAlphabet x.val)=encodeNat (x*y) := by
  let fm := finiteMachine m.tm
  let source := wordMulInput m x y
  let refInput := (upstreamCodec.input (x,y)).map m.inputAlphabet.symm
  let output := (encodeNat (x*y)).map m.outputAlphabet.symm
  let n := (m.outputsFun (x,y)).steps
  have hstart : eraseSymbols m.tm (initList fm source)=initList m.tm refInput :=
    lift_input_exact m.tm refInput
  have h : (fun z => Option.bind z m.tm.step)^[n] (some (initList m.tm refInput))=
      some (haltList m.tm output) := (m.outputsFun (x,y)).evals_in_steps
  rw [← hstart] at h
  obtain ⟨finish,hrun,hfinish⟩ := finite_machine_preserves_steps m.tm (initList fm source) _ n h
  have halt : finish.l=none := congrArg TM2.Cfg.l hfinish
  have hlist : (finish.stk m.tm.k₁).map Subtype.val=output := by
    have hr := congrArg (fun c : m.tm.Cfg => c.stk m.tm.k₁) hfinish
    simpa [eraseSymbols,haltList] using hr
  refine ⟨finish,hrun,halt,?_⟩
  change (finish.stk fm.k₁).map (m.outputAlphabet ∘ Subtype.val)=_
  rw [← List.map_map,show (finish.stk fm.k₁).map Subtype.val=output from hlist]
  simp [output,List.map_map,Function.comp_def]

noncomputable def wordMultiply (m : MulMachine upstreamCodec) {w : ℕ}
    (allocation : Allocation (finiteMachine m.tm) w) (C x y : ℕ) : Run (List Bool) :=
  runWordIO (finiteMachine m.tm) allocation.layout allocation.symbols allocation.control
    (allStacks m.tm) (wordMulInput m x y) (fun x => m.outputAlphabet x.val) C
    ⟨0,fun _ => 0,fun _ => 0⟩

theorem word_multiply_exact (m : MulMachine upstreamCodec) {w : ℕ}
    (a : Allocation (finiteMachine m.tm) w) (b C x y : ℕ)
    (hC : ∀ n, m.time n≤C*((n+1)*bits n)) (hb : 0<b) (hx : x<2^b) (hy : y<2^b)
    (room : ∀ k, a.layout.capacity k=
      2^(2*bits b+bits (2+6*(C+1)*commandBudget (finiteMachine m.tm)))) :
    let run := wordMultiply m a C x y
    run.value=encodeNat (x*y) ∧
    run.trace.cost (bitWordTariff (w+1))≤(w+1)*
      (3*(allStacks m.tm).length+transportWords*(upstreamCodec.input (x,y)).length+
        (m.outputsFun (x,y)).steps*stepWords (finiteMachine m.tm) a.symbols a.control+
        (4+a.symbols.commandWords*(encodeNat (x*y)).length)) := by
  let fm := finiteMachine m.tm
  let source := wordMulInput m x y
  let n := (m.outputsFun (x,y)).steps
  obtain ⟨finish,hrun,halt,hout⟩ := finite_mul_execution m x y
  have hlen : source.length=(upstreamCodec.input (x,y)).length := word_mul_input_length m x y
  have hin := upstreamLengths.inputBound x y b hx hy
  have hin' : source.length≤2*b := hlen ▸ hin
  have ht : n≤C*((source.length+1)*bits source.length) := by
    rw [hlen]
    exact (m.outputsFun (x,y)).steps_le_m.trans (hC _)
  have hRoom : source.length<a.layout.capacity fm.k₀ := by
    rw [room]
    have hp := stack_addresses_fit fm source b (C+1) 0 hb hin' (Nat.zero_le _)
      (initList fm source) rfl fm.k₀
    simpa [initList] using hp
  obtain ⟨he,hc⟩ := run_word_io_exact fm a.layout a.symbols a.control (allStacks m.tm)
    (all_stacks_complete m.tm) source (fun x => m.outputAlphabet x.val) b C n hb hin' room hRoom
    finish hrun halt ht ⟨0,fun _ => 0,fun _ => 0⟩ (bitWordTariff (w+1))
  have ho := congrArg List.length hout
  simp only [List.length_map] at ho
  change (finish.stk fm.k₁).length=(encodeNat (x*y)).length at ho
  refine ⟨he.trans hout,?_⟩
  change _≤(w+1)*(3*(allStacks m.tm).length+transportWords*(upstreamCodec.input (x,y)).length+
    n*stepWords fm a.symbols a.control+(4+a.symbols.commandWords*(encodeNat (x*y)).length))
  simpa only [hlen,ho,bitWordTariff,wordMultiply,source,fm] using hc

/-- The physical-input variant accepts source addresses and tag table
addresses. At this interface the list relating those words to the wanted
input appears only in the specification. -/
theorem word_multiply_from_buffer_exact (m : MulMachine upstreamCodec) {w : ℕ}
    (a : Allocation (finiteMachine m.tm) w) (b C x y : ℕ)
    (hC : ∀ n, m.time n≤C*((n+1)*bits n)) (hb : 0<b) (hx : x<2^b) (hy : y<2^b)
    (room : ∀ k, a.layout.capacity k=
      2^(2*bits b+bits (2+6*(C+1)*commandBudget (finiteMachine m.tm))))
    (pairs : List (InputCell w × LiveSymbol m.tm m.tm.k₀))
    (input : pairs.map Prod.snd=wordMulInput m x y) (initial : State (w+1))
    (tag : ∀ p∈pairs, ∃ h : (initial.memory p.1.source).val+p.1.table.val<2^(w+1),
      let t : Word (w+1) := ⟨(initial.memory p.1.source).val+p.1.table.val,h⟩
      initial.memory t=a.symbols.cellCode m.tm.k₀ p.2 ∧
        SeparateInput a.layout m.tm.k₀ p.1.source ∧ SeparateInput a.layout m.tm.k₀ t ∧
        ∀ k, p.1.source≠a.layout.slot k ∧ t≠a.layout.slot k) :
    let run := runWordFromBuffer (finiteMachine m.tm) a.layout a.symbols a.control (allStacks m.tm)
      (pairs.map Prod.fst) (fun x => m.outputAlphabet x.val) C initial
    run.value=encodeNat (x*y) ∧
    run.trace.cost (bitWordTariff (w+1))≤(w+1)*
      (3*(allStacks m.tm).length+11*(upstreamCodec.input (x,y)).length+
        (m.outputsFun (x,y)).steps*stepWords (finiteMachine m.tm) a.symbols a.control+
        (4+a.symbols.commandWords*(encodeNat (x*y)).length)) ∧
    ∀ output : List (Word (w+1)), output.Nodup → output.length=(encodeNat (x*y)).length →
      let store := runWordBuffers (finiteMachine m.tm) a.layout a.symbols a.control (allStacks m.tm)
        (pairs.map Prod.fst) (fun x => m.outputAlphabet x.val) output C initial
      (∀ p∈output.zip (encodeNat (x*y)), store.value.memory p.1=bitWord w p.2) ∧
      store.trace.cost (bitWordTariff (w+1))≤(w+1)*
        (3*(allStacks m.tm).length+11*(upstreamCodec.input (x,y)).length+
          (m.outputsFun (x,y)).steps*stepWords (finiteMachine m.tm) a.symbols a.control+
          (4+(a.symbols.commandWords+3)*(encodeNat (x*y)).length)) := by
  let fm := finiteMachine m.tm
  obtain ⟨fin,hrun,halt,hout⟩ := finite_mul_execution m x y
  have hlen : pairs.length=(upstreamCodec.input (x,y)).length := by
    rw [← word_mul_input_length m x y,← input,List.length_map]
  have hin := upstreamLengths.inputBound x y b hx hy
  rw [← hlen] at hin
  have hf : 0≤(C+1)*(((pairs.map Prod.snd).length+1)*bits (pairs.map Prod.snd).length) :=
    Nat.zero_le _
  have hfit := stack_addresses_fit fm (pairs.map Prod.snd) b (C+1) 0 hb
    (by simpa only [List.length_map] using hin) hf (initList fm (pairs.map Prod.snd)) rfl fm.k₀
  have hroom : pairs.length<a.layout.capacity fm.k₀ := by
    rw [room]
    simpa [initList] using hfit
  have htime : (m.outputsFun (x,y)).steps≤C*((pairs.length+1)*bits pairs.length) := by
    rw [hlen]
    exact (m.outputsFun (x,y)).steps_le_m.trans (hC _)
  have hinput := show (fun z => Option.bind z fm.step)^[(m.outputsFun (x,y)).steps]
      (some (initList fm (pairs.map Prod.snd)))=some fin from by rw [input]; exact hrun
  obtain ⟨he,hcost,hWrite⟩ := run_word_from_buffer_exact fm a.layout a.symbols a.control (allStacks m.tm)
    (all_stacks_complete m.tm) pairs (fun x => m.outputAlphabet x.val) b C _ hb hin
    room hroom fin hinput halt htime initial (bitWordTariff (w+1)) tag
  have ho : (fin.stk fm.k₁).length=(encodeNat (x*y)).length := by
    simpa only [List.length_map] using congrArg List.length hout
  refine ⟨he.trans hout,by simpa only [hlen,ho,bitWordTariff,fm] using hcost,?_⟩
  intro output unique len
  have hlenOut : output.length=(fin.stk fm.k₁).length := len.trans ho.symm
  obtain ⟨hw,hc⟩ := hWrite output unique hlenOut
  refine ⟨?_,by simpa only [hlen,ho,bitWordTariff,fm] using hc⟩
  simpa only [show (fin.stk fm.k₁).map (fun x => m.outputAlphabet x.val)=
    encodeNat (x*y) from hout,fm] using hw

def wordMulTariff (A b : ℕ) : ℕ :=
  A*(bits (max 1 b))^2*max 1 b

theorem word_mul_tariff_mono (A : ℕ) : Monotone (wordMulTariff A) := by
  intro a b h
  have hm : max 1 a≤max 1 b := max_le_max le_rfl h
  unfold wordMulTariff
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (bits_mono hm) _)) hm

theorem word_mul_tariff_positive (A b : ℕ) (hb : 0<b) :
    wordMulTariff A b=A*(bits b)^2*b := by
  simp [wordMulTariff,Nat.max_eq_right hb]

/-- Establish the measured multiplier interface using the RAM block
trace, charging a full address-width word for every executed instruction. -/
theorem word_backend_exists (m : MulMachine upstreamCodec) (C : ℕ)
    (hC : ∀ n, m.time n≤C*((n+1)*bits n)) :
    ∃ (multiplier : Multiplier) (A : ℕ), multiplier.Bounded (wordMulTariff A) := by
  classical
  let fm := finiteMachine m.tm
  let finite : ∀ k, Fintype (fm.Γ k) := fun k => inferInstanceAs (Fintype (LiveSymbol m.tm k))
  obtain ⟨fixed,allocation⟩ := allocate_word_machine fm finite C
  let extra := bits (2+6*(C+1)*commandBudget fm)
  let width (b : ℕ) := fixed+(2*bits b+extra)
  let alloc (b : ℕ) : Allocation fm (width b) := Classical.choose (allocation b)
  have capacity b := (Classical.choose_spec (allocation b)).1
  have heads b := (Classical.choose_spec (allocation b)).2.1
  have control b := (Classical.choose_spec (allocation b)).2.2
  let q := 13+3*headCasesBudget fm finite
  let j := 1+3*controlCasesBudget fm+q*commandBudget fm
  let startup := 3*(allStacks m.tm).length+4
  let wp := fixed+extra+3
  let A := wp*(startup+2*transportWords+6*C*j+2*q)
  let operand (x y : ℕ) := max 1 (max (Nat.size x) (Nat.size y))
  let execute (x y : ℕ) := wordMultiply m (alloc (operand x y)) C x y
  have positive (x y : ℕ) : 0<operand x y := Nat.succ_le_iff.mp (le_max_left _ _)
  have fitsX (x y : ℕ) : x<2^operand x y :=
    Nat.size_le.mp ((le_max_left _ _).trans (le_max_right _ _))
  have fitsY (x y : ℕ) : y<2^operand x y :=
    Nat.size_le.mp ((le_max_right _ _).trans (le_max_right _ _))
  have hRun (x y : ℕ) :=
    word_multiply_exact m (alloc (operand x y)) (operand x y) C x y hC (positive x y)
      (fitsX x y) (fitsY x y) (capacity (operand x y))
  refine ⟨⟨fun x y => (decodeNat (execute x y).value,
    (execute x y).trace.cost (bitWordTariff (width (operand x y)+1))),?_⟩,A,?_⟩
  · intro x y
    change decodeNat (execute x y).value=x*y
    rw [show (execute x y).value=encodeNat (x*y) from (hRun x y).1]
    exact decode_encodeNat _
  · intro x y bound hx hy
    let b := operand x y
    let steps := (m.outputsFun (x,y)).steps
    have hb : 1≤b := positive x y
    have hd : 1≤bits b := Nat.succ_pos _
    have hbits : b≤max 1 bound := max_le_max le_rfl (max_le (Nat.size_le.mpr hx) (Nat.size_le.mpr hy))
    have hin := upstreamLengths.inputBound x y b (fitsX x y) (fitsY x y)
    have hprod : x*y<2^(2*b) := by
      rw [two_mul,pow_add]
      exact (Nat.mul_le_mul_right _ (fitsX x y).le).trans_lt
        (Nat.mul_lt_mul_of_pos_left (fitsY x y) (Nat.two_pow_pos _))
    have hout : (encodeNat (x*y)).length≤2*b :=
      upstreamLengths.outputBound (x*y) (2*b) hprod
    have hstep : steps≤6*C*bits b*b := binary_step_bound _ b C steps hb hin
      ((m.outputsFun (x,y)).steps_le_m.trans (hC _))
    have hw : width b+1≤wp*bits b := by
      dsimp only [wp,width]
      have h := Nat.mul_le_mul_left (fixed+extra+1) hd
      rw [Nat.mul_one] at h
      rw [show fixed+extra+3=(fixed+extra+1)+2 by omega,Nat.add_mul]
      omega
    have hq : (alloc b).symbols.commandWords=q := by
      change 13+3*(alloc b).symbols.maxCases=_
      rw [show (alloc b).symbols.maxCases=headCasesBudget fm finite from heads b]
    have hj : stepWords fm (alloc b).symbols (alloc b).control=j := by
      unfold stepWords
      rw [hq,show (alloc b).control.cases.length=controlCasesBudget fm from control b]
    have hz : 1≤bits b*b := Nat.mul_pos hd hb
    have hw' : b≤bits b*b := by simpa using Nat.mul_le_mul_right b hd
    have hc := (hRun x y).2
    change (execute x y).trace.cost (bitWordTariff (width b+1))≤_ at hc
    rw [show stepWords fm (alloc b).symbols (alloc b).control=j from hj,
      show (alloc b).symbols.commandWords=q from hq] at hc
    change (execute x y).trace.cost (bitWordTariff (width b+1))≤wordMulTariff A bound
    have hmono : wordMulTariff A b≤wordMulTariff A bound := by
      rw [word_mul_tariff_positive A b hb]
      unfold wordMulTariff
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (bits_mono hbits) _)) hbits
    refine hc.trans (le_trans ?_ hmono)
    rw [word_mul_tariff_positive A b hb]
    have hs : steps*j≤(6*C*j)*(bits b*b) :=
      (Nat.mul_le_mul_right j hstep).trans_eq (by ring)
    have hi : transportWords*(upstreamCodec.input (x,y)).length≤(2*transportWords)*b :=
      (Nat.mul_le_mul_left _ hin).trans_eq (by ring)
    have ho : q*(encodeNat (x*y)).length≤(2*q)*b :=
      (Nat.mul_le_mul_left _ hout).trans_eq (by ring)
    have hsetup : startup≤startup*(bits b*b) := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left startup hz
    have hin' := Nat.mul_le_mul_left (2*transportWords) hw'
    have hout' := Nat.mul_le_mul_left (2*q) hw'
    calc
      _ ≤ (wp*bits b)*((startup+2*transportWords+6*C*j+2*q)*(bits b*b)) := by
        refine Nat.mul_le_mul hw ?_
        calc
          _ = startup+transportWords*(upstreamCodec.input (x,y)).length+steps*j+
              q*(encodeNat (x*y)).length := by dsimp only [startup,steps]; ring
          _ ≤ startup+(2*transportWords)*b+(6*C*j)*(bits b*b)+(2*q)*b :=
            Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hi startup) hs) ho
          _ ≤ _ := by
            rw [Nat.add_mul,Nat.add_mul,Nat.add_mul]
            exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hsetup hin') le_rfl) hout'
      _ = _ := by dsimp only [A]; ring

/-- The word-block backend closes the existing arithmetic allowance.
The coefficient depends only on the fixed multiplication machine. -/
theorem word_solver_exponent
    (statement : IntegerMultBounds.MathlibTM2.Statement) (W : ℕ) (hW : 1≤W) :
    ∃ (multiplier : Multiplier) (A : ℕ),
      multiplier.Bounded (wordMulTariff A) ∧
      ∀ (weights : List ℤ) (target : ℤ)
        (distinct : Distinct (fun i : Fin weights.length => weights[i])),
        let B := 2*(draftAccounts weights target).2
        let M := wordMulTariff A
        let d := widthBudget weights.length (primeMagnitudeBits weights)
        let a := reductionConstant A 2*d^3
        (backend multiplier).Realizes (tariff W M) B ∧
        (tariff W M).FastThrough B a ∧
        ((runDraftRAM weights target).trace.cost (tariff W M):ℝ)≤
          (8*(W:ℝ))*
            ((6144*draftOverheadPolynomial weights.length (primeMagnitudeBits weights) a*
              ((weights.length:ℝ)+1)^2+12*(weights.length:ℝ)+262185)*
                (2:ℝ)^((432838/1000000:ℝ)*weights.length)) := by
  obtain ⟨κ,hκ,m,hm⟩ := statement
  obtain ⟨C,hC⟩ := uniform_step_tariff m.time κ hκ.le hm
  obtain ⟨multiplier,A,hM⟩ := word_backend_exists m C hC
  refine ⟨multiplier,A,hM,?_⟩
  intro weights target distinct
  let M := wordMulTariff A
  have h := polynomial_allowance_fast_through weights target W M A 2 distinct
    (fun b _ hb => (word_mul_tariff_positive A b hb).le)
  exact ⟨backend_realizes multiplier M hM (word_mul_tariff_mono A) W _,h,
    run_draft_ram_exponential weights target distinct (tariff W M) _ hW h⟩

end AlteaLeanBridge
