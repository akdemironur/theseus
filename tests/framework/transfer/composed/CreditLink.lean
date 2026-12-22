import CreditQuery
import Install
import Theseus.Logic.Normal

namespace PublicCalls.Credit
open Theseus Theseus.Logic Theseus.Tests.RecurrenceSource

theorem complete : Complete program (thenResult first second) :=
  pending (Install.series 3 (by decide)) (Charge.provider Install.linked (n := 8) (by unfold Fits; decide))

theorem safe : NormalResult program 4 := complete.verified.normal

theorem bill :
    (thenResult first second).slots = 4 ∧ (thenResult first second).events 1 = [] := ⟨rfl,rfl⟩

#print axioms complete
#print axioms safe
#print axioms bill
end PublicCalls.Credit
