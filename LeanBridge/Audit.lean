import WordMultiplier
import RetunedKaratsuba

namespace AlteaLeanBridge

open Turing
open DistinctSums.Executable.BitRAM

private def smokeMachine : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Bool
  main := false
  σ := Unit
  initialState := ()
  m label := if label then .halt else .push () (fun _ => true) (.goto (fun _ => true))

private def smokeRun (input : List Bool) : List Bool × ℕ :=
  let start := initList smokeMachine input
  let stop := haltList smokeMachine (true::input)
  let result := execute smokeMachine start ⟨2,stop,rfl,rfl⟩
  (result.1.stk (),result.2)

#guard smokeRun [] == ([true],2)
#guard smokeRun [false,true] == ([true,false,true],2)

private def smokeIndexed (input : List Bool) : List Bool × ℕ × ℕ × ℕ :=
  let loaded := loadInput smokeMachine input
  let result := replay smokeMachine 4 loaded.1
  let output := (result.1.bank ()).read
  (output.1,loaded.2,result.2,output.2)

#guard smokeIndexed [] == ([true],0,5,1)
#guard smokeIndexed [false,true] == ([true,false,true],2,5,3)

private def smokeTagged : List (Bool ⊕ Bool) × ℕ × ℕ :=
  let right := StackCells.writeMapped Sum.inr StackCells.empty [false,true]
  let left := StackCells.writeMapped Sum.inl right.1 [true,false,true]
  (left.1.read.1,right.2,left.2)

#guard smokeTagged == ([.inl true,.inl false,.inl true,.inr false,.inr true],2,3)

private def smokeBinaryMachine : TM2ComputableAux (Bool ⊕ Bool) Bool where
  tm := {
    K := Bool
    k₀ := false
    k₁ := true
    Γ b := if b then Bool else Bool ⊕ Bool
    Λ := Unit
    main := ()
    σ := Bool
    initialState := false
    Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Bool))
    m _ := .peek false (fun _ v =>
      match v with | none => false | some (.inl b) | some (.inr b) => b)
      (.push true id .halt) }
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _

private def smokeBinary (x y : List Bool) :=
  let run := runBinary smokeBinaryMachine 1 x y
  (run.output,run.ingress,run.commands,run.egress)

#guard smokeBinary [] [] == ([false],0,4,1)
#guard smokeBinary [] [true,false] == ([true],2,4,1)
#guard smokeBinary [false,true] [true] == ([false],3,4,1)

private def smokeTransfer : State 4 :=
  { pc := 0
    registers := fun r => if r=0 then 3 else if r=1 then 7 else if r=3 then 8 else 0
    memory := fun a => if a=3 then 1 else if a=9 then 12 else 0 }

#guard (runWords (transferWord 4) 4 smokeTransfer).value.memory 7 == 12
#guard (runWords (transferWord 4) 4 smokeTransfer).value.memory 9 == 12

private def smokeCopies := copySymbols
  [⟨3,7,8⟩,⟨4,6,8⟩] {smokeTransfer with memory :=
    fun a => if a=8 then 11 else smokeTransfer.memory a}

#guard smokeCopies.value.memory 7 == 12
#guard smokeCopies.value.memory 6 == 11
#guard smokeCopies.trace.cost ⟨1,fun _ => 0,fun _ => 0⟩ == 14

private def smokeLayout : StackLayout Unit 4 :=
  uniformStackLayout 0 4 (fun _ => 0) (fun _ _ _ => Subsingleton.elim _ _)

private def smokeHeadCode (_ : Unit) (x : Option Bool) : Word 5 :=
  match x with | none => 0 | some false => 1 | some true => 2

private def smokeHeads : HeadTable (fun _ : Unit => Bool) 4 where
  code := smokeHeadCode
  cases _ := [none,some false,some true]
  complete _ x := by rcases x with _|(_|_) <;> decide
  injective _ := by
    intro a b h
    rcases a with _|(_|_) <;> rcases b with _|(_|_) <;> first | rfl | nomatch h
  emptyCode _ := rfl
  maxCases := 3
  bounded _ := by decide

private def smokeControlCode (x : Bool × Unit) : Word 5 := if x.1 then 1 else 0

private def smokeControl : ControlTable Bool Unit 4 where
  code := smokeControlCode
  cases := [(false,()),(true,())]
  complete x := by rcases x with ⟨(_|_),⟨⟩⟩ <;> decide
  injective := by
    intro a b h
    rcases a with ⟨(_|_),⟨⟩⟩ <;> rcases b with ⟨(_|_),⟨⟩⟩ <;> first | rfl | nomatch h

private def smokeWordIO (input : List Bool) :=
  runWordIO smokeMachine smokeLayout smokeHeads smokeControl [()] input id 3
    ⟨0,fun _ => 0,fun _ => 0⟩

#guard (smokeWordIO []).value == [true]
#guard (smokeWordIO [false,true]).value == [true,false,true]
#guard (smokeWordIO []).trace.cost ⟨1,fun _ => 0,fun _ => 0⟩ > 0

private def smokeWordBuffer : Run (List Bool) :=
  let init : State 5 :=
    ⟨0,fun _ => 0,fun a => if a=19 ∨ a=24 then 1 else if a=25 then 2 else 0⟩
  runWordFromBuffer smokeMachine smokeLayout smokeHeads smokeControl [()]
    [⟨18,24⟩,⟨19,24⟩] id 3 init

#guard smokeWordBuffer.value == [true,false,true]
#guard smokeWordBuffer.trace.cost ⟨1,fun _ => 0,fun _ => 0⟩ ==
  (smokeWordIO [false,true]).trace.cost ⟨1,fun _ => 0,fun _ => 0⟩+8

private def smokeWordBothBuffers : Run (State 5) :=
  let init : State 5 :=
    ⟨0,fun _ => 0,fun a => if a=19 ∨ a=24 then 1 else if a=25 then 2 else 0⟩
  runWordBuffers smokeMachine smokeLayout smokeHeads smokeControl [()]
    [⟨18,24⟩,⟨19,24⟩] id [26,27,28] 3 init

#guard ([26,27,28] : List (Word 5)).map smokeWordBothBuffers.value.memory == [1,0,1]
#guard smokeWordBothBuffers.trace.cost ⟨1,fun _ => 0,fun _ => 0⟩ ==
  smokeWordBuffer.trace.cost ⟨1,fun _ => 0,fun _ => 0⟩+9

#print axioms execute_exact
#print axioms tape_run_exact
#print axioms transition_commands
#print axioms step_finite_symbols
#print axioms stack_addresses_fit
#print axioms tape_tariff_bound
#print axioms capacity_bits_bound
#print axioms tape_solver_exponent
#print axioms indexed_tape_solver_exponent
#print axioms push_word_spec
#print axioms pop_word_spec
#print axioms peek_word_spec
#print axioms stack_words_cost
#print axioms region_address_injective
#print axioms callback_load_spec
#print axioms replay_line_exact
#print axioms replay_exact
#print axioms load_binary_exact
#print axioms read_binary_exact
#print axioms run_binary_exact
#print axioms transfer_word_memory
#print axioms word_stack_push
#print axioms word_stack_pop
#print axioms word_stack_peek
#print axioms guarded_word_stack_read
#print axioms push_slot_memory
#print axioms copy_buffer_exact
#print axioms stack_codes_exist
#print axioms finite_line_semantics
#print axioms finite_machine_preserves_steps
#print axioms select_coded_label
#print axioms dispatch_slot_exact
#print axioms access_slot_exact
#print axioms reachable_line_fits
#print axioms canonical_buffer_bit
#print axioms compile_line_exact
#print axioms run_compiled_exact
#print axioms run_word_io_exact
#print axioms load_input_cells_exact
#print axioms run_word_from_buffer_exact
#print axioms read_output_into_exact
#print axioms word_multiply_exact
#print axioms word_multiply_from_buffer_exact
#print axioms word_backend_exists
#print axioms word_solver_exponent
#print axioms retuned_karatsuba_numbers
#print axioms rounded_retuned_karatsuba_budget
#print axioms stage_width_charge
#print axioms binary_multiplier_bounded
#print axioms measured_binary_solver_exponent

end AlteaLeanBridge
