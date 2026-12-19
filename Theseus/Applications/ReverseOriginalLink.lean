import Theseus.Applications.ReverseCompat
import Theseus.Library.Reverse.Client
import Theseus.Library.Reverse.Instance

namespace Theseus.Applications.Range
open Library.Reverse Logic

theorem compare : VerifiedMain program (· = 42) (fun _ => False) :=
  Client.caller (l := source.loc) rfl (implementation matches_program source_valid)

end Theseus.Applications.Range
