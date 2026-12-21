import MixIteratorCore

noncomputable section
namespace IteratorJoin.Mix
open Theseus Framework Logic Logic.Indexed Library Library.Mini Iris Iris.BI
local bi (IProp CppGF)

variable {c : Caller.Views} {p : Program} {a : Input} {k : Code} {vs : Stack}
  {γ : GName} {ptr : Caller.Saved} {name : String} {i : Nat} {x : Item}

theorem runNamed (spec : Caller.Spec p c) (h : Assumptions c a k)
    (ptrOK : Saved a ptr name i x) :
    Rule γ p (input a k vs) a.m (inventory c γ a ptr) k vs
      (savedResult c γ a ptr name i x) := by
  refine finish ptrOK (gather _ _ _) ?_
  intro hist Φ F next
  by_cases large : a.q.cap < a.n
  · apply grown (vs:=vs) spec h large hist Φ F
    intro e mid w
    simp only [Join.Site.arm,site]
    iintro ⟨W,⟨%r,%facts,A⟩,F⟩
    obtain ⟨rfl,rfl,price,ready⟩ := facts
    simp only [resume]
    iapply readSize (vs:=vs) (γ:=γ) (r:=r) (tag:=true) spec h price ready _ Φ F
      (fun e out w => by rw [List.append_assoc];exact next e out _) $$ [$W $A $F]
  · apply kept (vs:=vs) spec h large hist Φ F
    intro e mid w
    simp only [Join.Site.arm,site]
    iintro ⟨W,⟨%r,%facts,A⟩,F⟩
    obtain ⟨rfl,rfl,price,ready⟩ := facts
    simp only [resume]
    iapply readSize (vs:=vs) (γ:=γ) (r:=r) (tag:=false) spec h price ready _ Φ F
      (fun e out w => by rw [List.append_assoc];exact next e out _) $$ [$W $A $F]

end IteratorJoin.Mix
