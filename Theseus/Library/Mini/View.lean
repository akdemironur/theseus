import Theseus.Library.Mini.Ownership
import Theseus.Library.Mini.Contract

/-! Linking borrowed identities to live member observations. -/
noncomputable section
namespace Theseus.Library.Mini
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {s : Site} {q : State} {m : Memory} {x : Item} {i : Nat} {γ : GName}

theorem Ready.inspect (h : Ready m s q) (borrow : q.Borrow i x) : Projection m x := by
  have entry := h.items x borrow.mem
  have active := entry.layout.direct
  refine ⟨active.address,active.designate,x.payload,?_,entry.payload.load (by intro bad; cases bad)⟩
  exact active.member (f := ⟨"d5",false,some x.payload,0⟩) rfl rfl

theorem representation.inspect (l : Layout m s q) (borrow : q.Borrow i x) :
    heap γ m ∗ representation γ s q ⊢ ⌜Projection m x⌝ := by
  refine (representation.read l).trans ?_
  iintro %h
  ipureintro
  exact h.inspect borrow

def concrete : View where
  live s q m := Layout m s q
  own := representation
  legal h := h.legal
  runtime h := h.runtime
  address h := h.vector.direct.address
  extend h keep rt := h.transport (fun j mem lt => keep j lt mem) rt
  inspect := representation.inspect

end Theseus.Library.Mini
