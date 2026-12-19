import Theseus.Run

/-! Kernel reduction of a single run suffices for existence. No
positive or negative universal result follows from this check. -/
namespace Theseus.Library.Execution

private def normal : Option Outcome → Option Int
  | some (.normal n) => some n
  | _ => none

private theorem normal_eq {o : Option Outcome} {n : Int} (h : normal o = some n) :
    o = some (.normal n) := by
  match o with
  | none => contradiction
  | some (.normal _) => exact congrArg (fun z => some (Outcome.normal z)) (Option.some.inj h)
  | some (.fault _) | some (.terminated _) => contradiction

def result (p : Program) (fuel : Nat) := normal (run p fuel (initial p))

theorem completed {p : Program} {n : Int} (fuel : Nat) (ok : result p fuel = some n) :
    run p fuel (initial p) = some (.normal n) := normal_eq ok

theorem witness {p : Program} {n : Int} (fuel : Nat) (ok : result p fuel = some n) :
    OutcomeOf p (.normal n) :=
  initial_sound (completed fuel ok)

end Theseus.Library.Execution
