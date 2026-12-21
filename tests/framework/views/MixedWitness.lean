import MixedSource
import Theseus.RunTrace
import Theseus.Library.Execution
import Theseus.Library.Dynamic.EventWitness

/-! Independent observations on the imported executable. The reachable
    destructor entries have the same roots and order as the registrations.
    The single dynamic allocation belongs to the first list. -/
namespace Theseus.Tests.MixedWitness
open RollbackTrace MixedSource
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def order : List Event :=
  [.entered ⟨⟨7,0⟩,0,"_ZN7IntListD1Ev"⟩,.entered ⟨⟨4,0⟩,0,"_ZN9UniqueIntD1Ev"⟩,
    .entered ⟨⟨1,0⟩,0,"_ZN7IntListD1Ev"⟩]

private def normal : Option (List Event × Outcome) → Option (List Event × Int)
  | some (w,.normal n) => some (w,n)
  | _ => none

private theorem extract {r : Option (List Event × Outcome)}
    (h : normal r = some (order,42)) : r = some (order,.normal 42) := by
  match r with
  | some (w,.normal n) =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rfl
  | none | some (_, .fault _) | some (_, .terminated _) => contradiction

theorem trace : Walk program .all (initial program) order (.final (.normal 42)) :=
  record_sound (fuel := 800) (extract (by decide +kernel))

def lifetime : List AllocationTrace.Event :=
  [.acquire ⟨12,false,1⟩,.release ⟨12,false,1⟩,.boundary []]

theorem released : AllocationTrace.Projection program .all (initial program) lifetime
    (.final (.normal 42)) := by
  have observed : AllocationTrace.record program 800 (initial program) = lifetime :=
    by decide +kernel
  rw [← observed]
  exact AllocationTrace.record_sound (Library.Execution.completed 800 (by decide +kernel))

#print axioms trace
#print axioms released

end Theseus.Tests.MixedWitness
