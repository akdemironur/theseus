import Theseus.Memory
import Theseus.Library.Search.Public

/-! The public aggregate type shared by the two search signatures.
The typed offsets and distinct member identities are checked separately
from every algorithm or iterator implementation. -/
namespace Theseus.Library.Search
namespace Source
variable (d : Template)

def rangeRecord : Record :=
  {name := d.rangeName,fields := [⟨d.firstField,.uint,false⟩,
    ⟨d.lastField,.uint,false⟩,⟨d.keyField,d.elem,false⟩]}

end Source

structure RangeLayout (d : Template) : Prop where
  range : ∀ records, Memory.layout records (records.length+1) (Source.rangeRecord d).fields =
    .ok ⟨12,4,[(0,4),(4,4),(8,4)]⟩
  first : Memory.isBaseSlot ⟨d.firstField,.uint,false⟩ = false
  last : Memory.isBaseSlot ⟨d.lastField,.uint,false⟩ = false
  key : Memory.isBaseSlot ⟨d.keyField,d.elem,false⟩ = false
  ids : [d.firstField,d.lastField,d.keyField].Nodup

set_option maxRecDepth 5000 in
theorem Selection.rangeLayout (c : Selection) : RangeLayout c.template := by
  cases c <;> constructor <;> first | intro records; rfl' | decide +kernel

end Theseus.Library.Search
