import JoinIterator

namespace IteratorJoin
open Theseus Framework Logic Logic.Indexed Library Library.Mini Iris Iris.BI
local bi (IProp CppGF)

variable {c : Caller.Views} {p : Program} {a : Input} {k : Code} {vs : Stack}
  {mid out : Memory} {γ : GName} {tag : Bool} {r : Result} {e : Exit} {w : Word}
  {i : Nat} {x : Item}

theorem Observed.costed (h : Observed c a tag r mid out e w) :
    out.blocks.size = a.m.blocks.size + cost a tag + 1 := by
  rw [h.observer.size,h.charge]

theorem Observed.preserved (h : Observed c a false r mid out e w)
    (borrow : a.q.Borrow i x) :
    r.q.Borrow i x ∧ (heap γ out ∗ c.v.own γ a.s r.q ⊢ ⌜Projection out x⌝) := by
  have same : r.q = a.q := by cases h.cut.effect; rfl
  have valid : r.q.Borrow i x := same.symm ▸ borrow
  exact ⟨valid,c.v.inspect h.vector valid⟩

theorem Observed.expired (h : Observed c a true r mid out e w)
    (borrow : a.q.Borrow i x) :
    (∀ j, ¬r.q.Borrow j x) ∧ out.blocks[x.root]? = some none := by
  cases h.cut.effect with
  | published _ _ _ _ change =>
    refine ⟨change.invalidates borrow,h.observer.dead _ ?_⟩
    exact ((change.expired x.root).mpr (.inr ⟨x,borrow.mem,by simp [Item.owns]⟩)).2

/-- A fresh size observation does not resurrect the old designation. -/
theorem Observed.noDereference (h : Observed c a true r mid out e w)
    (borrow : a.q.Borrow i x) : ¬Projection out x := by
  intro projection
  have invalid := (h.expired borrow).2
  have bad := projection.designate
  by_cases nz : x.root = 0
  · simp [Memory.designate,Memory.element,Memory.storageAt,Item.loc,nz,Bind.bind,Except.bind] at bad
  · simp [Memory.designate,Memory.element,Memory.storageAt,Item.loc,nz,invalid,Bind.bind,Except.bind] at bad

theorem Observed.noLostAlternative (h : Observed c a true r mid out e w) :
    ¬ Observed c a false r mid out e w := by
  intro other
  have first := h.costed
  have second := other.costed
  simp [cost] at first second
  omega

theorem Observed.noSilentPublication (h : Observed c a true r mid out e w) :
    e = .value (.num a.q.size) ∧ w ≠ [] := by
  refine ⟨h.exit,?_⟩
  simp [h.history,events,Grow.completedEvents]

theorem Observed.wrongIndex {j : Nat} (h : Observed c a false r mid out e w)
    (borrow : a.q.Borrow i x) (different : i ≠ j) : ¬r.q.Borrow j x := by
  have same : r.q = a.q := by cases h.cut.effect; rfl
  have legal := c.v.legal h.vector
  rw [same] at legal ⊢
  have distinct : a.q.items.Nodup := by
    refine legal.separate.imp ?_
    intro x y apart eq
    subst y
    exact apart x.root (by simp [Item.owns]) (by simp [Item.owns])
  intro wrong
  exact different ((List.Nodup.getElem?_inj borrow.within distinct).mp (borrow.trans wrong.symm))

#print axioms Observed.noDereference
end IteratorJoin
