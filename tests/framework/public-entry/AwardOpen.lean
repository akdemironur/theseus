import AwardBody
import Theseus.Framework.Client
import Theseus.Framework.PublicEntry
import Theseus.Library.Tutorial.Contract

namespace AwardCase
open Theseus Logic Framework

open scoped Theseus.Framework.PublicEntry in
theorem caller {p : Program} (entry : PublicEntry p body) (spec : Library.Tutorial.Spec p) :
    VerifiedMain p (· = 42) (fun _ => False) := by
  cpp_client

end AwardCase
