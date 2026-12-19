import Theseus.Framework.Automatic.Observation
import Theseus.Framework.Expression
import Theseus.Library.Bonus.Bonus
import Theseus.Library.Bonus.BonusAlt

namespace Theseus.Applications.Credit
open Logic Library.Bonus Framework Framework.Automatic

def literalBonus := cpp_select% (select bonus_declarations (.free "bonus"))
def combined := cpp_select% (select bonusAlt_declarations (.free "bonus"))

theorem single {p : Program} (d : Definition p) (same : d.fn = literalBonus.fn) :
    Observation p d.key 5 := by
  apply Observation.constant d
  · rw [← d.name,same]
    rfl
  all_goals first | (rw [same]; rfl) | rfl

theorem summed {p : Program} (d : Definition p) (same : d.fn = combined.fn) :
    Observation p d.key 5 := by
  apply Observation.evaluated d
  · rw [← d.name,same]
    rfl
  all_goals try (rw [same]; rfl)
  intro m
  refine Read.add (Γ := []) (x := 2) (y := 3) rfl ?_ (Read.lit rfl) (Read.lit rfl) ?_ m Provides.empty
  · exact ⟨rfl,rfl,rfl⟩
  · unfold Fits; decide

end Theseus.Applications.Credit
