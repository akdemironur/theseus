import Theseus.Applications.ChainSite
import Theseus.Applications.ChainCallerGeneric
import Theseus.Applications.ChainAPI
import Theseus.Library.IntList.Links

namespace Theseus.Applications.Lists
open Library.IntList Library.IntList.Caller Logic

theorem compare : VerifiedMain program (· = 42) (fun _ => False) :=
  verify Nodes.launch (by decide) (by decide) (Nodes.implementation linked)

end Theseus.Applications.Lists
