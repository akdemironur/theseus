import Theseus.Library.Method
import Theseus.Logic.StableRules

/-! The receiver and a fresh pointer occupy automatic storage. The
extra machine slots are never visible to the dynamic observer. -/
namespace Theseus.Library
open Logic Logic.Indexed

variable {p : Program} {m : Memory} {cls fn : String} {result : Ty} {a : Addr}
  {i : Info} {k : Code} {vs : Stack} {n : Nat}

namespace Method

theorem pad_inventory : SameInventory m (padded m n) :=
  (Changes.holes _ _ (fun _ => False)).inventory

theorem receiver_inventory : SameInventory m (frame cls a .none m) :=
  .auto (b := self cls a) rfl rfl

theorem stable_enter {barrier : Bool} {code : Stmt} {order : List Nat} {args : Stack}
    (plain : isVirtual fn = false)
    (defn : p.funcs.find? (·.name == fn) =
      some ⟨fn,[⟨"this",.ptr (.record cls),false⟩],result,code,barrier⟩)
    (phase : dispatchPhase m (.loc a) k = .loc a) (ok : m.constantFloor = none)
    (room : m.blocks.size + 1 ≤ 2^31)
    (root : m.mostDerived (.ptr a) = .ok (.loc a))
    (check : m.checkCall (.loc a) = .ok ()) (className : m.recordName (.ptr a) = .ok cls)
    (hd : gather order args = ([.ptr a],vs)) :
    Stable p (.live (.invoke i fn order :: k) args m)
      (.live (.exec code :: .endCall fn result :: (if barrier then .barrier :: k else k))
        vs (frame cls a .none m)) :=
  Stable.one (invoke_eq (arg := .none) plain defn phase ok room trivial root check className hd)
    rfl receiver_inventory

theorem stable_leave :
    Stable p (.live (.leave :: k) vs (padded (frame cls a .none m) n))
      (.live k vs (padded m (n+1))) := by
  refine Stable.leave ?_ (leave_padded_eq rfl _) ?_
  · have empty : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
    simp [Memory.actions,padded,frame,scope,empty]
  · exact (receiver_inventory.trans pad_inventory).symm.trans pad_inventory

end Method

end Theseus.Library
