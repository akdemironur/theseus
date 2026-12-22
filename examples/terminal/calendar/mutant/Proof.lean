import Spec
import Theseus.Framework.Playback

namespace App
open Theseus Framework

private def start := State.live [.invoke ⟨.bool,.prvalue,"calendar"⟩ symbol [0]] [.num 2000] {}

/-- This separate target refutes the original law on a disposable mutant. -/
theorem result : Claim program := by
  have trace : Reaches program .all start (.final (.normal 0)) :=
    Playback.witness 200 (by decide +kernel)
  intro law
  obtain ⟨_,_,run⟩ := law 2000 (by unfold Logic.Fits; decide) (by decide) {}
    rfl (by decide) (by decide) ⟨.bool,.prvalue,"calendar"⟩ [] []
  have eq : Outcome.normal 0 = Outcome.normal 1 := Playback.returns (z := 1) trace run
  exact (by decide : (0 : Int) ≠ 1) (Outcome.normal.inj eq)

end App
