import JoinSaved
import Theseus.Library.Mini.Implementation
import Theseus.Library.Mini.Links

/-! The exact public header link. The client is an open composition of
    the selected reserve and size operations under arbitrary caller code. -/
namespace IteratorJoin
open Theseus Library.Mini Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

theorem linked {a : Input} {k : Code} {vs : Stack} {γ : GName}
    (h : Assumptions views a k) :
    Rule γ program (input a k vs) a.m (own views γ a) k vs (result views γ a) :=
  joined (implementation Library.Mini.linked) h

theorem linkedSaved {a : Input} {k : Code} {vs : Stack} {γ : GName}
    {ptr : Caller.Saved} {name : String} {i : Nat} {x : Item}
    (h : Assumptions views a k) (ptrOK : Saved a ptr name i x) :
    Rule γ program (input a k vs) a.m iprop(own views γ a ∗ ptr.rights γ) k vs
      (savedResult views γ a ptr name i x) :=
  withSaved (implementation Library.Mini.linked) h ptrOK

#print axioms linked
#print axioms linkedSaved
end IteratorJoin
