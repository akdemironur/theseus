import Theseus.Library.Mini.TrackedRule
import Theseus.Library.Mini.Links

open Theseus Theseus.Logic Theseus.Library.Mini

example : Tracked.Delete program Tracked.concrete concretePlan :=
  Tracked.delete_rule linked

example (m out : Memory) (q : Plan) (x : Item) (d : Tracked.Disposed m out q x) :
    ¬ ItemAt out q x :=
  fun h => d.expired ⟨_,h.layout.direct.present⟩

example (m out : Memory) (q : Plan) (x : Item) (d : Tracked.Disposed m out q x) :
    out.blocks[x.payload.block]? = some none ∧ out.blocks[x.plan.block]? = some none :=
  ⟨d.released _ (by simp [Item.owns,Item.payload]),d.released _ (by simp [Item.owns,Item.plan])⟩

example (a c : Int) : (Budget.mk a c 2147483646).record.record = ⟨a,c,2147483647⟩ := rfl
example (a c : Int) : (Budget.mk a c 2147483647).record.destroyed ≠ -2147483648 := by
  change (2147483647 : Int) ≠ -2147483648
  decide
