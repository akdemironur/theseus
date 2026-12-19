import Theseus.Library.Mini.TrackedInit
import Theseus.Library.Mini.LocalSite

/-! Physical layout and transport for a local Tracked object. -/
namespace Theseus.Library.Mini
open Logic Logic.Indexed

def Item.localHeader (x : Item) (id : String) (phase := Phase.live) : Block :=
  {x.header phase with storage := .auto, destructor := none, localDecl := some id}

structure LocalItem (m : Memory) (r : Plan) (x : Item) (id : String) : Prop where
  direct : Method.Direct m x.loc (x.localHeader id .live) trackedCls
  members : Tracked.Members m r x

theorem LocalItem.transport {m out : Memory} {r : Plan} {x : Item} {id : String}
    (h : LocalItem m r x id) (keep : ∀ j, x.owns j → Kept m out j)
    (rt : out.constantFloor = none) : LocalItem out r x id :=
  ⟨kept_direct h.direct (keep _ ⟨Nat.le_refl _,by simp [Item.loc]⟩) rt,
    h.members.transport keep rt⟩

end Theseus.Library.Mini
