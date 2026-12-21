import ClientAB
import Theseus.RunTrace
import Theseus.Library.Execution

/-! Observe the exact destructor order with the interpreter alone. -/
namespace InvokeCases.Reach
open Theseus RollbackTrace

def expected : List Event :=
  [.entered ⟨⟨11,0⟩,0,"_ZN9OwnerCellD1Ev"⟩,.entered ⟨⟨6,0⟩,0,"_ZN9OwnerCellD1Ev"⟩]

private def read : Option (List Event × Outcome) → Option (List Event × Int)
  | some (w,.normal n) => some (w,n)
  | _ => none

private theorem checked {p : Program} {w : List Event} {n : Int} (fuel : Nat)
    (ok : read (record p fuel (initial p)) = some (w,n)) :
    Walk p .all (initial p) w (.final (.normal n)) := by
  apply record_sound (fuel := fuel)
  generalize record p fuel (initial p) = run at *
  match run with
  | some (ev,.normal x) =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
    rfl
  | none | some (_, .fault _) | some (_, .terminated _) => contradiction

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000
theorem order : Walk Pair.clientAB .all (initial Pair.clientAB) expected (.final (.normal 7)) :=
  checked 512 (by decide +kernel)

end InvokeCases.Reach
