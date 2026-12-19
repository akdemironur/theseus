import Theseus.Library.Mini.Layout

open Theseus Theseus.Logic Theseus.Library Theseus.Library.Mini

/-- A live shared plan immediately before an empty automatic vector.
All scalar members have generation zero. -/
private def plan : Plan := ⟨"p",1⟩
private def site : Site := ⟨"v",5⟩
private def initial : Memory := ⟨#[none,
    some (plan.header .live),
    some (Library.OneField.member plan.root 0 .int (.num (-1))),
    some (Library.OneField.member plan.root 4 .int (.num (-1))),
    some (Library.OneField.member plan.root 8 .int (.num 0)),
    some (site.header .live),
    some (Library.OneField.member site.root 0 (.ptr planTy) (.ptr plan.loc)),
    some (Library.OneField.member site.root 8 tableTy (.ptr .null)),
    some (Library.OneField.member site.root 16 .int (.num 0)),
    some (Library.OneField.member site.root 20 .int (.num 0))],[]⟩

example : Layout initial site (Mini.State.empty plan) := by
  refine ⟨⟨⟨by decide,rfl,Nat.zero_lt_one,rfl,.inl rfl,rfl,rfl,rfl,rfl⟩,
    ⟨.ptr plan.loc,rfl⟩,⟨.ptr .null,rfl⟩,⟨.num 0,rfl⟩,⟨.num 0,rfl⟩⟩,
    ⟨⟨by decide,rfl,Nat.zero_lt_one,rfl,.inl rfl,rfl,rfl,rfl,rfl⟩,
    ⟨.num (-1),rfl⟩,⟨.num (-1),rfl⟩,⟨.num 0,rfl⟩⟩,
    by simp [Mini.State.empty],fun _ => rfl,fun ne => False.elim (ne rfl),
    Mini.State.empty_legal plan,?_,?_⟩
  · simp [Mini.State.empty,Mini.State.owns,Mini.State.dynamic,Site.owns,Plan.owns,inside,site,plan]
    omega
  · simp [Mini.State.empty,Mini.State.dynamic,inside]

-- A vector cannot own the plan, even through an element subobject.
example {s : Site} {q : Mini.State} {m : Memory} (h : Layout m s q)
    {x : Item} (mem : x ∈ q.items) : x.plan.block ≠ q.plan.root := by
  intro same
  exact h.external x.plan.block (.inr (.inr ⟨x,mem,by simp [Item.owns,Item.plan]⟩))
    (by rw [same]; simp [Plan.owns])

-- A retired plan invalidates the structural precondition.
example {s : Site} {q : Mini.State} {m : Memory} (dead : m.blocks[q.plan.root]? = some none) :
    ¬ Layout m s q := by
  intro layout
  have present := layout.plan.direct.present
  rw [show q.plan.loc.block = q.plan.root from rfl,dead] at present
  cases present
