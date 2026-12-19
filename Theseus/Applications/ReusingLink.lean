import Theseus.Applications.ReusingOpen
import Theseus.Library.Mini.ClientSource
import Theseus.Library.Mini.Implementation
import Theseus.Library.Mini.Links
import Theseus.Logic.Normal

namespace Theseus.Applications.Reusing
open Library.Mini Logic

theorem compare : VerifiedMain program (· = 42) (fun _ => False) :=
  verify clientEntry clientValid (implementation linked)

theorem verified : VerifiedMain program (· = 42) (fun _ => False) :=
  caller (implementation linked)

theorem safe : NormalResult program 42 := verified.normal

end Theseus.Applications.Reusing
