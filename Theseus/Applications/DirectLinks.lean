import Theseus.Applications.ReferenceDirect
import Theseus.Applications.SignedDirect
import Theseus.Applications.DialDirect
import Theseus.Applications.IncrementAdapter
import Theseus.Applications.SignedWrite
import Theseus.Applications.DialWrite
import Theseus.Logic.Normal

namespace Theseus.Applications
open Logic

theorem referenceDirectVerified : VerifiedMain reference (· = 82) (fun _ => False) :=
  Linked.link reference_bump bump_spec referenceDirect

theorem signedDirectVerified : VerifiedMain signedProgram (· = 20) (fun _ => False) :=
  signedDirect fun n fit room => (signedWrite n fit room).spec

theorem dialDirectVerified : VerifiedMain Trial.Dial.program (· = 15) (fun _ => False) :=
  dialDirect fun n lo hi => (dialWrite n lo hi).spec

theorem referenceDirectSafe : NormalResult reference 82 := referenceDirectVerified.normal
theorem signedDirectSafe : NormalResult signedProgram 20 := signedDirectVerified.normal
theorem dialDirectSafe : NormalResult Trial.Dial.program 15 := dialDirectVerified.normal

end Theseus.Applications
