import Theseus.Applications.Owner
import Theseus.Library.Unique.Methods

/-! Comparison only. The replacement model and all its public
propositions reduce to the launch model. The implementation module
itself has no dependency on the methods imported here. -/
namespace Theseus.Applications.Owner
open Library Library.Unique

theorem sameRepresentation : representation = concrete := rfl

theorem exactType {p : Program} (link : Header.Linked library p) : Spec p concrete :=
  implementation link

end Theseus.Applications.Owner
