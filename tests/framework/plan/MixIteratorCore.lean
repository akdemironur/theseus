import JoinSaved
import Theseus.Framework.Spatial

/-! The caller retains its pointer between vector ownership and the
    budget. Reserve needs both outside resources and must return the
    exact saved slot even on the publishing branch. -/
noncomputable section
namespace IteratorJoin.Mix
open Theseus Framework Logic Logic.Indexed Library Library.Mini Iris Iris.BI
local bi (IProp CppGF)

variable {c : Caller.Views} {p : Program} {a : Input} {k : Code} {vs : Stack}
  {γ : GName} {ptr : Caller.Saved} {name : String} {i : Nat} {x : Item}

def inventory (c : Caller.Views) (γ : GName) (a : Input) (ptr : Caller.Saved) :=
  iprop(c.pv.own γ a.q.plan a.b ∗ ptr.rights γ ∗ c.v.own γ a.s a.q)

theorem gather (A F B : Assertion) : Take iprop(A ∗ F ∗ B) iprop(B ∗ A) F :=
  (Take.right A (Take.last F (Take.self B))).pair (Take.first (Take.self A) F)

/-- Both the routing proof and the complete two-operation proof are parameters. -/
theorem finish (ptrOK : Saved a ptr name i x)
    (cut : Take (inventory c γ a ptr) (own c γ a) (ptr.rights γ))
    (call : Rule γ p (input a k vs) a.m (own c γ a) k vs (result c γ a)) :
    Rule γ p (input a k vs) a.m (inventory c γ a ptr) k vs
      (savedResult c γ a ptr name i x) := by
  apply Take.rule call cut
  intro e out w
  unfold result savedResult
  iintro ⟨⟨%tag,%r,%mid,%seen,A⟩,P⟩
  iexists tag,r,mid
  iframe
  ipureintro
  refine ⟨seen,ptrOK.points,seen.sameSlot ptrOK,?_⟩
  cases tag
  · exact .inl ⟨rfl,(seen.preserved (γ:=γ) ptrOK.borrowed).1⟩
  · exact .inr ⟨rfl,(seen.expired ptrOK.borrowed).2,seen.noDereference ptrOK.borrowed⟩

/-- Recover the public grouping. This conversion is common to every arm. -/
theorem canonical (call : Rule γ p (input a k vs) a.m (inventory c γ a ptr) k vs
      (savedResult c γ a ptr name i x)) :
    Rule γ p (input a k vs) a.m iprop(own c γ a ∗ ptr.rights γ) k vs
      (savedResult c γ a ptr name i x) := by
  refine call.consequence ?_ (fun _ _ _ => .rfl)
  unfold inventory own usingPlan
  exact sep_assoc.mp.trans (sep_comm.mp.trans sep_assoc.mp)

end IteratorJoin.Mix
