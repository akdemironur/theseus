import Theseus.Library.Dynamic.RollbackResults

open Theseus Theseus.Logic Theseus.Library.Dynamic
open Theseus.Library.Dynamic.Rollback

example : VerifiedMain rollbackProgram (· = 17) (fun _ => False) := verified
example : ¬ VerifiedMain rollbackProgram (· = 0) (fun _ => False) :=
  wrong_result (by decide)

-- A trailing initializer has not run. The array is gone but the exception
-- object is still available to the handler.
example (m : Memory) (z : Int) :
    (restored m z).blocks[m.blocks.size]? = some none ∧
    (restored m z).load (raised m).loc = .ok (.num z) :=
  ⟨reclaimed m z,exception_live m z⟩

example (j : Nat) (b : Block) : returned.blocks[j]? ≠ some (some b) := empty j b

-- The fixed witness records a matching release before memory erasure.
example : ∃ j, AllocationTrace.Projection rollbackProgram .all (initial rollbackProgram)
    [.acquire ⟨j,true,4⟩, .release ⟨j,true,4⟩, .boundary []] (.final (.normal 17)) :=
  event_witness
