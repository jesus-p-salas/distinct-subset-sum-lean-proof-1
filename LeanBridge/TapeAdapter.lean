import Arithmetic
import Mathlib.Computability.TuringMachine.Computable

/-! Checked evaluator for a supplied stack machine. The stopping proof is
erased. The charged run neither computes a time bound nor reads a proof
witness to choose how many machine steps to execute. -/

namespace AlteaLeanBridge

open Turing
open DistinctSums.Executable.BitRAM.Arithmetic

private def advance (m : FinTM2) (c : Option m.Cfg) : Option m.Cfg :=
  c.bind m.step

/-- Reaching the absorbing halt configuration in a finite number of steps. -/
def Halts (m : FinTM2) (c : m.Cfg) : Prop :=
  ∃ n out, (advance m)^[n] (some c)=some out ∧ out.l=none

private theorem step_none_of_halt (m : FinTM2) (c : m.Cfg) (h : c.l=none) :
    m.step c=none := by
  cases c with
  | mk label v stack =>
    change label=none at h
    subst label
    rfl

private theorem step_definite (m : FinTM2) (c : m.Cfg) {next : m.Cfg}
    (h : m.step c=some next) : c.l≠none := by
  intro hz
  rw [step_none_of_halt m c hz] at h
  cases h

private noncomputable def haltRank (m : FinTM2) (c : m.Cfg) (h : Halts m c) : ℕ := by
  classical
  exact Nat.find h

private theorem rank_witness (m : FinTM2) (c : m.Cfg) (h : Halts m c) :
    ∃ out, (advance m)^[haltRank m c h] (some c)=some out ∧ out.l=none := by
  classical
  exact Nat.find_spec h

private theorem next_halt (m : FinTM2) (c next : m.Cfg) (h : Halts m c)
    (hs : m.step c=some next) : Halts m next := by
  obtain ⟨n,out,he,hl⟩ := h
  cases n with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at he
    exact (step_definite m c hs (he ▸ hl)).elim
  | succ n =>
    rw [Function.iterate_succ_apply] at he
    change (advance m)^[n] (m.step c)=some out at he
    rw [hs] at he
    exact ⟨n,out,he,hl⟩

private theorem rank_decreases (m : FinTM2) (c next : m.Cfg) (h : Halts m c)
    (hs : m.step c=some next) (hn : Halts m next) :
    haltRank m next hn<haltRank m c h := by
  classical
  obtain ⟨out,he,hl⟩ := rank_witness m c h
  cases eq : haltRank m c h with
  | zero =>
    rw [eq,Function.iterate_zero,id_eq,Option.some.injEq] at he
    exact (step_definite m c hs (he ▸ hl)).elim
  | succ n =>
    rw [eq,Function.iterate_succ_apply] at he
    change (advance m)^[n] (m.step c)=some out at he
    rw [hs] at he
    have hk : haltRank m next hn≤n := Nat.find_min' hn ⟨out,he,hl⟩
    omega

/-- Execute until the machine really halts, counting executed transitions. -/
def execute (m : FinTM2) (c : m.Cfg) (h : Halts m c) : m.Cfg × ℕ :=
  match hs : m.step c with
  | none => (c,0)
  | some next =>
    let rest := execute m next (next_halt m c next h hs)
    (rest.1,rest.2+1)
termination_by haltRank m c h
decreasing_by exact rank_decreases m c next h hs _

theorem execute_exact (m : FinTM2) (n : ℕ) (c out : m.Cfg) (h : Halts m c)
    (he : (advance m)^[n] (some c)=some out) (hl : out.l=none) :
    execute m c h=(out,n) := by
  induction n generalizing c out with
  | zero =>
    simp only [Function.iterate_zero,id_eq,Option.some.injEq] at he
    subst out
    have hs := step_none_of_halt m c hl
    rw [execute]
    split
    · rfl
    · rename_i next hn
      rw [hs] at hn
      cases hn
  | succ n ih =>
    rw [Function.iterate_succ_apply] at he
    cases hs : m.step c with
    | none =>
      have hz (k : ℕ) : (advance m)^[k] none=none := Function.iterate_fixed (by rfl) _
      change (advance m)^[n] (m.step c)=some out at he
      rw [hs,hz] at he
      cases he
    | some next =>
      have hp : (advance m)^[n] (some next)=some out := by
        change (advance m)^[n] (m.step c)=some out at he
        simpa only [hs] using he
      rw [execute]
      split
      · rename_i hz
        rw [hs] at hz
        cases hz
      · rename_i next' hs'
        have hEq := Option.some.inj (hs'.symm.trans hs)
        subst next'
        rw [ih next out (next_halt m c next h hs) hp hl]

/-- A concrete input/output codec and a count for transport to and from
the machine's stacks. The driver measures the machine's transitions
separately from the transport. -/
structure MulCodec where
  InSym : Type
  OutSym : Type
  input : ℕ × ℕ → List InSym
  output : ℕ → List OutSym
  decode : List OutSym → ℕ
  decodeCorrect : ∀ x, decode (output x)=x

abbrev MulMachine (e : MulCodec) :=
  TM2ComputableInTime e.input e.output (fun p : ℕ × ℕ => p.1*p.2)

private def inputStack {e : MulCodec} (m : MulMachine e) (x y : ℕ) :
    List (m.tm.Γ m.tm.k₀) := (e.input (x,y)).map m.inputAlphabet.invFun

private def inputCfg {e : MulCodec} (m : MulMachine e) (x y : ℕ) : m.tm.Cfg :=
  initList m.tm (inputStack m x y)

private def outputStack {e : MulCodec} (m : MulMachine e) (z : ℕ) :
    List (m.tm.Γ m.tm.k₁) := (e.output z).map m.outputAlphabet.invFun

private def outputCfg {e : MulCodec} (m : MulMachine e) (z : ℕ) : m.tm.Cfg :=
  haltList m.tm (outputStack m z)

private theorem outputs_iterate {e : MulCodec} (m : MulMachine e) (x y : ℕ) :
    (advance m.tm)^[(m.outputsFun (x,y)).steps] (some (inputCfg m x y))=
      some (outputCfg m (x*y)) :=
  (m.outputsFun (x,y)).evals_in_steps

private theorem machine_halts {e : MulCodec} (m : MulMachine e) (x y : ℕ) :
    Halts m.tm (inputCfg m x y) :=
  ⟨(m.outputsFun (x,y)).steps,outputCfg m (x*y),outputs_iterate m x y,rfl⟩

/-- The unbounded driver takes no fuel or time function at runtime. -/
def tapeRun {e : MulCodec} (m : MulMachine e) (x y : ℕ) : m.tm.Cfg × ℕ :=
  execute m.tm (inputCfg m x y) (machine_halts m x y)

theorem tape_run_exact {e : MulCodec} (m : MulMachine e) (x y : ℕ) :
    tapeRun m x y=(outputCfg m (x*y),(m.outputsFun (x,y)).steps) :=
  execute_exact _ _ _ _ _ (outputs_iterate m x y) rfl

/-- A per-transition tariff and an independent bit-linear input/output
transport tariff. The selected constants have to be supplied by a RAM
simulation of the concrete machine and codec. -/
structure SimulationTariff where
  perTransition : ℕ
  perInputBit : ℕ
  perOutputBit : ℕ

def SimulationTariff.run {e : MulCodec} (r : SimulationTariff) (m : MulMachine e)
    (x y : ℕ) : ℕ × ℕ :=
  let exec := tapeRun m x y
  let output := (exec.1.stk m.tm.k₁).map m.outputAlphabet.toFun
  (e.decode output,
    r.perTransition*exec.2+r.perInputBit*(e.input (x,y)).length+r.perOutputBit*output.length)

private theorem read_output_stack {e : MulCodec} (m : MulMachine e) (z : ℕ) :
    ((outputCfg m z).stk m.tm.k₁).map m.outputAlphabet.toFun=e.output z := by
  simp [outputCfg,haltList,outputStack,List.map_map,Function.comp_def]

theorem SimulationTariff.run_correct {e : MulCodec} (r : SimulationTariff)
    (m : MulMachine e) (x y : ℕ) :
    (r.run m x y).1=x*y := by
  simp only [SimulationTariff.run,tape_run_exact,read_output_stack,e.decodeCorrect]

/-- Lift the charged evaluator to the multiplier interface used by Newton
division and the solver. -/
def tapeMultiplier {e : MulCodec} (r : SimulationTariff) (m : MulMachine e) : Multiplier :=
  ⟨r.run m,r.run_correct m⟩

theorem tape_multiplier_cost_exact {e : MulCodec} (r : SimulationTariff)
    (m : MulMachine e) (x y : ℕ) :
    ((tapeMultiplier r m).run x y).2=
      r.perTransition*(m.outputsFun (x,y)).steps+
        r.perInputBit*(e.input (x,y)).length+r.perOutputBit*(e.output (x*y)).length := by
  simp only [tapeMultiplier,SimulationTariff.run,tape_run_exact,read_output_stack]

theorem tape_multiplier_time {e : MulCodec} (r : SimulationTariff) (m : MulMachine e) (x y : ℕ) :
    ((tapeMultiplier r m).run x y).2≤
      r.perTransition*m.time (e.input (x,y)).length+
        r.perInputBit*(e.input (x,y)).length+r.perOutputBit*(e.output (x*y)).length := by
  simp only [tapeMultiplier,SimulationTariff.run,tape_run_exact,read_output_stack]
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (m.outputsFun (x,y)).steps_le_m) _) _

end AlteaLeanBridge
