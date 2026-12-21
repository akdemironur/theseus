import LowerTyped
import LowerSource
import Theseus.Framework.LowerTarget
import Theseus.Framework.SelectionMode

namespace Theseus.Tests.Lowering
open Framework Framework.Lower

def sumDef := cpp_select% (select program_declarations (.free "for_sum")
  (some "int (int)"))

def findDef := cpp_select% (select program_declarations (.free "for_find")
  (some "int (SearchKey &)"))

def member := cpp_select% (Framework.field program_declarations "SearchKey" "value")

theorem included : member.layout.owner = field.owner ∧ member.slot = 0 ∧
    member.field = ⟨field.id,.int,false⟩ := ⟨rfl,rfl,rfl⟩

end Theseus.Tests.Lowering
