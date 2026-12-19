import Theseus.Library.Reverse.Program
import Theseus.Run

/-! A single concrete path. The universal argument has no dependency on this file. -/
namespace Theseus.Library.Reverse

private def normal : Option Outcome → Option Int
  | some (.normal n) => some n
  | _ => none

private theorem normal_eq {o : Option Outcome} {n : Int} (h : normal o = some n) :
    o = some (.normal n) := by
  match o with
  | none => contradiction
  | some (.normal _) => exact congrArg (fun z => some (Outcome.normal z)) (Option.some.inj h)
  | some (.fault _) | some (.terminated _) => contradiction

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem witness : OutcomeOf program (.normal 42) :=
  initial_sound (fuel := 400) (normal_eq (by decide +kernel))

end Theseus.Library.Reverse
