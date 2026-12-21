import MixIteratorInline
import MixIteratorCut
import Theseus.Framework.Normalize

noncomputable section
namespace IteratorJoin.Mix
open Theseus Framework Logic Logic.Indexed Library Library.Mini Iris Iris.BI
local bi (IProp CppGF)

variable {c : Caller.Views} {p : Program} {a : Input} {k : Code} {vs : Stack}
  {γ : GName} {ptr : Caller.Saved} {name : String} {i : Nat} {x : Item}

theorem runCheckedShare (spec : Caller.Spec p c) (h : Assumptions c a k)
    (ptrOK : Saved a ptr name i x) :
    Rule γ p (input a k vs) a.m (inventory c γ a ptr) k vs
      (savedResult c γ a ptr name i x) := by
  cpp_share_terms =>
    refine finish ptrOK (extract _ _ _) ?_
    iter_expand spec h a p k vs γ

end IteratorJoin.Mix
