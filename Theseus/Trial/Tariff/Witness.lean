import Theseus.Trial.Tariff.Client

namespace Theseus.Trial.Tariff

set_option maxRecDepth 32768
theorem witness : OutcomeOf program (.normal 72) :=
  initial_sound (fuel := 250) (by rfl)

theorem exact_result (o : Outcome) : OutcomeOf program o ↔ o = .normal 72 :=
  ⟨only, fun h => h.symm ▸ witness⟩

end Theseus.Trial.Tariff
