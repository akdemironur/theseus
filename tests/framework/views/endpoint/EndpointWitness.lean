import EndpointResult
import EndpointLinked
import Theseus.Run

/-! Compute one path independently of the generic operation proofs.
    The clock limits this witness only. -/
namespace Theseus.Tests.QueueEndpoint.Sample
open Framework Library Library.Queue

set_option maxRecDepth 32768
set_option maxHeartbeats 4500000

private def number : Option Outcome → Option Int
  | some (.normal n) => some n
  | _ => none

theorem path {p : Program} {fuel : Nat}
    (found : number (run p fuel (startAt p Wrapped.view)) = some 9) :
    Reaches p .all (startAt p Wrapped.view) (.final (.normal 9)) := by
  have hit : run p fuel (startAt p Wrapped.view) = some (.normal 9) := by
    cases eq : run p fuel (startAt p Wrapped.view) with
    | none => rw [eq] at found; contradiction
    | some o =>
      rw [eq] at found
      cases o with
      | normal n => exact congrArg (fun x => some (Outcome.normal x)) (Option.some.inj found)
      | fault | terminated => contradiction
  obtain ⟨_,reach,done⟩ := run_sound (mode := .all) hit
  cases done
  exact reach

theorem pathA : Reaches Queue.clientA .all (startAt Queue.clientA Wrapped.view)
    (.final (.normal 9)) :=
  path (fuel := 1800) (by decide +kernel)

theorem pathB : Reaches Queue.clientB .all (startAt Queue.clientB Wrapped.view)
    (.final (.normal 9)) :=
  path (fuel := 1800) (by decide +kernel)

#print axioms pathA
#print axioms pathB
end Theseus.Tests.QueueEndpoint.Sample
