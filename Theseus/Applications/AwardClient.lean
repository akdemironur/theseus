import Theseus.Framework.Client
import Theseus.Library.Tutorial.Contract
import Theseus.Library.Tutorial.Program

namespace Theseus.Applications
open Logic Library.Tutorial

theorem awardCaller (spec : Spec program) :
    VerifiedMain program (· = 42) (fun _ => False) := by
  cpp_client

end Theseus.Applications
