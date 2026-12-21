import DirectUnique
import Theseus.Library.Unique.Implementation
import Theseus.Library.Unique.ClientEntry

namespace Theseus.Tests.DirectUnique
open Library.Unique Logic

theorem verifiedA : VerifiedMain programA (· = 42) (fun _ => False) :=
  callA (V := concrete) entryA (empty_spec linkA) (adopt_spec linkA) (move_spec linkA)
    (get_spec linkA) (release_spec linkA) (reset_spec linkA)
    (assign_spec linkA) (self_spec linkA) (destroy_spec linkA)

theorem verifiedB : VerifiedMain programB (· = 20) (fun _ => False) :=
  callB (V := concrete) entryB (empty_spec linkB) (adopt_spec linkB) (move_spec linkB)
    (get_spec linkB) (release_spec linkB) (reset_spec linkB)
    (assign_spec linkB) (self_spec linkB) (destroy_spec linkB)

#print axioms verifiedA
#print axioms verifiedB

end Theseus.Tests.DirectUnique
