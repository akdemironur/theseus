import EmptyQuery
import Install
import Theseus.Logic.Normal

namespace PublicCalls.Empty
open Theseus Theseus.Logic Theseus.Tests.RecurrenceSource

theorem complete : Complete program (thenResult first second) :=
  pending (Charge.provider Install.linked (n := 3) (by unfold Fits; decide)) (Install.series 0 (by decide))

theorem safe : NormalResult program 0 := complete.verified.normal

theorem bill :
    (thenResult first second).slots = 4 ∧ (thenResult first second).events 1 = [] := ⟨rfl,rfl⟩

#print axioms complete
#print axioms safe
#print axioms bill
end PublicCalls.Empty
