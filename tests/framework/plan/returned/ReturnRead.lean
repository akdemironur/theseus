import Theseus.Applications.OwnerInside
import MixOwnerCertificate
import JoinGate

/-! Reuse the same spatial demand and checked extraction for a guarded
    dereference and for the two operand orders of an ordinary getter. -/
noncomputable section
namespace MixOwner
open Theseus Library Library.Unique Applications.Owning Framework Framework.Automatic
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {V : Unique.View} {s : Site} {h : Holding} {xs zs : List Item}
  {u i l k : Info} {v : Value} {id : String} {n : Nat}

theorem guarded {j : Nat} {x : Int} {i' l' : Info} (method : Get p V)
    (cut : Focus id ⟨s,some (j,x)⟩ ⟨s,some (j,x)⟩ xs zs zs xs)
    (found : selected id s xs) (ty : i.ty = .ptr Unique.ty) (cast : l.ty = Unique.ty)
    (space : n + 1 ≤ 2^31) (route : Demand V s (some (j,x)) zs) :
    Returning (interface V) p xs n
      (.cast i' "LValueToRValue" (.unary l' "*" false
        (.call u getName [.unary i "&" false (.cast l "NoOp" (.var k id))])))
      (.num x) xs 1 :=
  Inside.returning (Inside.deref (a := ⟨j,0⟩) (getInside method cut found ty cast space route)
    (Applications.Owning.borrow cut))

end MixOwner
