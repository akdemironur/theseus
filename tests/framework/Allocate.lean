import Theseus.Framework.PairSelect
import Parcel

namespace checks
open Theseus Theseus.Framework Theseus.Logic

def newSlice := cpp_select% (select parcel_declarations (.constructor "sensors::Slice"))
def sliceLayout := cpp_select% (layout parcel "sensors::Slice")
def sliceShape := cpp_select% (Pair.describe newSlice)
def sliceEntry := cpp_select% (definition parcel "main")
def localInit := cpp_select% (do Part.binding (← Part.statement sliceEntry.fn.body 0))
def makeSlice := cpp_select% (Part.operand localInit.2 0)

theorem sliceLinked : Pair.Selected parcel sliceShape := by
  apply Pair.Selected.ofLink _ newSlice sliceLayout
  · constructor <;> first | rfl | decide | intro; rfl
  all_goals rfl

theorem allocateSlice (m : Memory) (nz : m.blocks.size ≠ 0)
    (runtime : m.constantFloor = none) (room : m.blocks.size + 6 ≤ 2^31) :
    let f := Pair.Allocation.mk sliceShape m 0 Addr.null
    Eval parcel makeSlice m.enter (.ptr f.object.loc) f.allocated.enter := by
  intro f
  apply Pair.Allocation.make (f := f) rfl rfl (by change sliceShape.ctor ≠ "main"; decide) sliceLinked nz runtime room
  · exact Eval.lit
  · exact Eval.cast Eval.lit (by decide) rfl

example : ¬Pair.Selected parcel {sliceShape with pointerArg := sliceShape.valueArg} :=
  fun h => h.valid.params rfl

end checks
