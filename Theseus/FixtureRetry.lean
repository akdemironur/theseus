import Theseus.FixtureOrdered

/- Build the two normal-exit certificates in sequence to limit peak memory. -/

namespace Theseus.Fixture
open CoreLife

-- Check the six orders of Root(log, i++, i++) in separate kernel calls.
-- This bounds the reduction cache without omitting any successors.
set_option Elab.async false in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 500000000 in
theorem retry_accepted : Accepted retry := by
  refine ⟨by decide +kernel, reduce_sound (n := 1000) (reduce_of_arms (k := 5) ?_)⟩
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Theseus.Fixture
