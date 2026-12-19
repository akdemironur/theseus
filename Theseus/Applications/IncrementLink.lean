import Theseus.Applications.IncrementAdapter
import Theseus.Logic.Linking
import Theseus.Logic.Reference

namespace Theseus.Applications
open Logic

/-- Hold the original open caller fixed when comparing implementations. -/
theorem implementationVerified : VerifiedMain reference (· = 82) (fun _ => False) :=
  Linked.link reference_bump bump_spec reference_client

end Theseus.Applications
