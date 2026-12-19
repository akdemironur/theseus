import Theseus.Library.Unique.Transfer

open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library.Unique Iris Iris.BI
local bi (IProp CppGF)

variable {γ : GName} {j : Nat} {x y : Int} {s d : Site}
  {m out : Memory} {q r : Point} {h : Holding}

-- Release gives the caller a reusable resource, including the right
-- to dispose of the old pointee. A scoped borrow must be returned.
example :
    asset γ (some (j,x)) ⊢ integer γ ⟨j,0⟩ 0 x ∗
      ∀ y : Int, integer γ ⟨j,0⟩ 0 y -∗ asset γ (some (j,y)) := asset.borrow

example : asset γ (some (j,x)) ∗ asset γ (some (j,y)) ⊢ False :=
  asset.exclusive

example : handle γ s q ∗ handle γ s r ⊢ False := by
  refine handle.exclusive.trans ?_
  iintro %ne
  exact (ne rfl).elim

example (dead : m.blocks[j]? = some none) :
    heap γ m ∗ asset γ (some (j,x)) ⊢ False := asset.stale dead

example (ready : Ready m s (targetOf h)) (next : Ready out s r)
    (effect : Theseus.Library.Unique.Post m out 2 (· = s.member) (targetOf h)) :
    heap γ m ∗ handle γ s (targetOf h) ∗ asset γ h ⊢ |==> (heap γ out ∗ handle γ s r) :=
  handle.transfer ready.layout ready.target next effect (fun _ eq => .inr eq)

example (old : Ready m s (targetOf h)) (src : Ready m d q)
    (dest : Ready out s q) (empty : Ready out d none) (ne : s.root ≠ d.root)
    (effect : Theseus.Library.Unique.Post m out 5 (fun i => i = s.member ∨ i = d.member) (targetOf h)) :
    heap γ m ∗ handle γ s (targetOf h) ∗ handle γ d q ∗ asset γ h ⊢
      |==> (heap γ out ∗ handle γ s q ∗ handle γ d none) :=
  handle.move old.layout src.layout old.target dest empty effect ne
    (fun _ inside => inside.imp Or.inr Or.inr)
