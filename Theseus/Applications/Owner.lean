import Theseus.Applications.OwnerCreate
import Theseus.Applications.OwnerMove
import Theseus.Applications.OwnerEnd

namespace Theseus.Applications.Owner
open Library Library.Unique

/-- The complete nine-operation interface under an arbitrary linked
translation unit. All effects use the imported definitions. -/
theorem implementation {p : Program} (link : Header.Linked library p) : Spec p representation :=
  ⟨empty link,adopt link,move link,observe link,giveUp link,replaceWith link,
   assign link,selfAssign link,destroy link⟩

end Theseus.Applications.Owner
