import DirectQueue
import Theseus.Library.Queue.Implementation
import Theseus.Library.Queue.Links

namespace Theseus.Tests.DirectQueue
open Library.Queue Logic

theorem verifiedA : VerifiedMain clientA (· = 0) (fun _ => False) :=
  callA (V := concrete) rfl (construct_spec linkA) (push_spec linkA) (pop_spec linkA)
    (size_spec linkA) (destroy_spec clientA)

theorem verifiedB : VerifiedMain clientB (· = 20) (fun _ => False) :=
  callB (V := concrete) rfl (construct_spec linkB) (push_spec linkB) (pop_spec linkB)
    (size_spec linkB) (destroy_spec clientB)

#print axioms verifiedA
#print axioms verifiedB

end Theseus.Tests.DirectQueue
