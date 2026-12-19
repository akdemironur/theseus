import Theseus.Library.Dynamic.RollbackProgram
import Theseus.Library.Dynamic.EventWitness
import Theseus.Library.Execution

namespace Theseus.Library.Dynamic.Rollback
open AllocationTrace

set_option maxRecDepth 8192 in
theorem event_witness :
    ∃ j, Projection rollbackProgram .all (initial rollbackProgram)
      [.acquire ⟨j,true,4⟩, .release ⟨j,true,4⟩, .boundary []] (.final (.normal 17)) :=
  array_witness (Execution.completed 100 (by decide +kernel)) (by decide +kernel)

theorem witness : OutcomeOf rollbackProgram (.normal 17) := by
  obtain ⟨_,path⟩ := event_witness
  exact ⟨_,path.reaches,by constructor⟩

end Theseus.Library.Dynamic.Rollback
