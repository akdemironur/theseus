import RecurrenceSource
import Theseus.RunTrace

namespace PublicCalls.Example
open Theseus Theseus.RollbackTrace Theseus.Tests.RecurrenceSource

private def finished : Option (List Event × Outcome) → Option (List Event × Int)
  | some (w,.normal n) => some (w,n)
  | _ => none

private theorem observed (x : Option (List Event × Outcome))
    (ok : finished x = some ([],40)) : x = some ([],.normal 40) := by
  match x with
  | some (_, .normal _) =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
    rfl
  | none | some (_, .fault _) | some (_, .terminated _) => contradiction

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem walk : Walk program .all (initial program) [] (.final (.normal 40)) :=
  record_sound (fuel := 768) (observed _ (by decide +kernel))

#print axioms walk
end PublicCalls.Example
