import StackIsolation
import HiddenOutcome

namespace BitStack.Abstract
open Theseus Logic Framework.Finite

/-- A dispatcher that takes the first match cannot detect an appended
    duplicate entry merely by testing its selected initial state. -/
def duplicate : Program := {program with funcs := program.funcs ++ [mainFn entryBody]}

theorem ambiguous :
    initial duplicate = initial program ∧ ¬ ExactEntry header duplicate entryBody := by
  refine ⟨rfl, fun h => ?_⟩
  have bad : 2 = 1 := congrArg List.length h.unique
  contradiction

theorem dropped :
    ¬ ExactEntry header program (.block []) := by
  intro wrong
  exact changedEntry wrong.dispatch rfl

theorem omitted : ¬ ExactEntry {header with funcs := header.funcs.tail} program entryBody := by
  intro wrong
  have bad : 7 = 6 := congrArg List.length wrong.functions
  contradiction

theorem wrongOrder : ¬ VerifiedMain program (· = 21020111) (fun _ => False) := by
  intro wrong
  exact (by decide : (20120111 : Int) ≠ 21020111) (Outcome.normal.inj (wrong.only witness))

theorem staleCodes : ¬ Sound {api with code := fun _ => 1} :=
  fun h => (by decide : ¬ (api.raw :: api.states.map (fun _ => (1 : Int))).Nodup) h.encodings

def noBound := {api with next := fun a xs =>
  match a with
  | .push x => (x :: xs,1)
  | other => transition other xs}

theorem notClosed : ¬ Sound noBound := by
  intro h
  have mem := (h.total (.push true) (by decide) [true,false] (by decide)).1
  exact (by decide : [true,true,false] ∉ api.states) mem

def missing : Model (List Bool) Command :=
  {api with actions := [Command.push false,Command.push true,Command.size]}

theorem uncovered : ¬ Covers missing header := by
  intro cover
  have bad : 6 = 5 := cover.2.2.1
  contradiction

theorem zeroDivisor : integerOp .int "/" 1 0 =
    .error (.ub "division or remainder by zero") := rfl

theorem overflowingQuotient : integerOp .int "%" (-2147483648) (-1) =
    .error (.ub "signed integer overflow") := rfl

/-- The actual positive witness rules out every coding and every choice
    of represented states for the mutated contract. -/
theorem impossibleFull : ¬ Hidden fullSucceeds program := by
  intro changed
  have seen := (assumingFull (p := program) rfl changed).only witness
  exact (by decide : (20120111 : Int) ≠ 20121111) (Outcome.normal.inj seen)

end BitStack.Abstract
