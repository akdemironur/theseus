import Theseus.Trial.Client

namespace Theseus.Trial

set_option maxRecDepth 32768
theorem witness : OutcomeOf program (.normal 27) :=
  initial_sound (fuel := 250) (by rfl)

theorem exact_result (o : Outcome) : OutcomeOf program o ↔ o = .normal 27 :=
  ⟨only, fun h => h.symm ▸ witness⟩

end Theseus.Trial
