import Theseus.Library.IntList.ClientSyntax
import Theseus.Library.IntList.Program

namespace Theseus.Applications.Nodes
open Library.IntList Library.IntList.Caller

theorem launch : Entry program (source "examples/library/list.cpp") ⟨7,42,9,20,false,false⟩ := rfl

end Theseus.Applications.Nodes
