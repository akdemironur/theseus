import Theseus.Header
import Theseus.Library.IntList.Library
import Theseus.Library.IntList.Program
import Theseus.Library.IntList.Public

namespace Theseus.Library.IntList

theorem linked : Header.Linked library program := by
  constructor <;> first | rfl | decide

theorem methods : library.funcs.map (·.name) =
    [nodeCtorName,ctorName,emptyName,pushName,popName,reverseName,clearName,dtorName] := rfl

theorem classes : library.records.map (·.name) = [nodeCls,cls] := rfl

end Theseus.Library.IntList
