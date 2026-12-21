import StackWitness
import StackLink

namespace BitStack
open Theseus Framework.Finite Logic

theorem exactResult (o : Outcome) : OutcomeOf program o ↔ o = .normal answer :=
  linked.exactResult witness o

/-- FIFO order swaps the decimal positions of the two pop results. -/
theorem wrongOrder : ¬VerifiedMain program (· = 21020111) (fun _ => False) := by
  intro wrong
  have eq := Outcome.normal.inj (wrong.only witness)
  exact (by decide : answer ≠ 21020111) eq

theorem staleCodes : ¬Sound {api with code := fun _ => 1} :=
  fun h => (by decide :
    ¬ (api.raw :: api.states.map (fun _ => (1 : Int))).Nodup) h.encodings

def noBound := {api with next := fun a xs =>
  match a with
  | .push x => (x :: xs,1)
  | other => transition other xs}

theorem notClosed : ¬Sound noBound := by
  intro h
  have mem := (h.total (.push true) (by decide) [true,false] (by decide)).1
  exact (by decide : [true,true,false] ∉ api.states) mem

def missing : Model (List Bool) Command := {api with actions := [Command.push false,Command.push true,Command.size]}

theorem uncovered : ¬Covers missing header := by
  intro cover
  have bad : 6 = 5 := cover.2.2.1
  contradiction

theorem zeroDivisor : integerOp .int "/" 1 0 =
    .error (.ub "division or remainder by zero") := rfl

theorem overflowingQuotient : integerOp .int "%" (-2147483648) (-1) =
    .error (.ub "signed integer overflow") := rfl

end BitStack
