import Theseus.Logic.Link
import Theseus.Logic.Reference

namespace Theseus.Logic

theorem reference_verified : VerifiedMain reference (· = 82) (fun _ => False) :=
  Linked.link reference_bump bump_spec reference_client

end Theseus.Logic
