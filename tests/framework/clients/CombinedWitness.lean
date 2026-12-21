import ClientAB
import ClientBA
import Theseus.RunTrace
import Theseus.Library.Execution
import Theseus.Library.Dynamic.EventWitness

/-! Independent fixed executions. The destructor observer and the
    allocation observer use ordinary interpreter transitions. Neither
    proof imports an API, an implementation proof or a client proof. -/
namespace Combined.Reachable
open Theseus RollbackTrace
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def entries : List Event :=
  [.entered ⟨⟨11,0⟩,0,"_ZN9OwnerCellD1Ev"⟩,.entered ⟨⟨6,0⟩,0,"_ZN9OwnerCellD1Ev"⟩]

private def normal : Option (List Event × Outcome) → Option (List Event × Int)
  | some (w,.normal n) => some (w,n)
  | _ => none

private theorem witnessed {p : Program} {fuel : Nat} {w : List Event} {n : Int}
    (done : normal (record p fuel (initial p)) = some (w,n)) :
    Walk p .all (initial p) w (.final (.normal n)) := by
  apply record_sound (fuel := fuel)
  generalize record p fuel (initial p) = run at *
  match run with
  | some (ev,.normal x) =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj done)
    rfl
  | none | some (_, .fault _) | some (_, .terminated _) => contradiction

theorem walkAB : Walk Pair.clientAB .all (initial Pair.clientAB) entries (.final (.normal 7)) :=
  witnessed (fuel := 512) (by decide +kernel)

theorem walkBA : Walk Pair.clientBA .all (initial Pair.clientBA) entries (.final (.normal 7)) :=
  witnessed (fuel := 512) (by decide +kernel)

theorem ab : OutcomeOf Pair.clientAB (.normal 7) := ⟨_,walkAB.reaches,.done⟩
theorem ba : OutcomeOf Pair.clientBA (.normal 7) := ⟨_,walkBA.reaches,.done⟩

def storage : List AllocationTrace.Event :=
  [.acquire ⟨7,false,1⟩,.release ⟨7,false,1⟩,.boundary []]

private theorem released {p : Program}
    (done : run p 512 (initial p) = some (.normal 7))
    (checked : AllocationTrace.record p 512 (initial p) = storage) :
    AllocationTrace.Projection p .all (initial p) storage (.final (.normal 7)) := by
  rw [← checked]
  exact AllocationTrace.record_sound done

theorem storageAB : AllocationTrace.Projection Pair.clientAB .all
    (initial Pair.clientAB) storage (.final (.normal 7)) :=
  released (Library.Execution.completed 512 (by decide +kernel)) (by decide +kernel)

theorem storageBA : AllocationTrace.Projection Pair.clientBA .all
    (initial Pair.clientBA) storage (.final (.normal 7)) :=
  released (Library.Execution.completed 512 (by decide +kernel)) (by decide +kernel)

#print axioms walkAB
#print axioms walkBA
#print axioms ab
#print axioms ba
#print axioms storageAB
#print axioms storageBA

end Combined.Reachable
