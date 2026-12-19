import Theseus.Library.Search.Syntax
import Theseus.Library.LocalAggregate

/-! The two aggregate layouts used by this algorithm. Scalar widths
and field offsets are computed by the target model. The declarations
come from overload and template resolution in the selected header. -/
namespace Theseus.Library.Search

structure Layout (d : Template) : Prop where
  cursor : ∀ records, Memory.layout records (records.length+1) (Source.cursorRecord d).fields =
    .ok ⟨8,8,[(0,8)]⟩
  pos : Memory.isBaseSlot ⟨d.posField,d.ptr,false⟩ = false

set_option maxRecDepth 5000 in
theorem Selection.layout (c : Selection) : Layout c.template := by
  cases c <;> constructor <;> first | intro records; rfl' | decide +kernel

end Theseus.Library.Search
