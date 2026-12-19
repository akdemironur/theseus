import DynamicHeap
import Theseus.Framework.FieldEffect
import Theseus.Framework.MethodBlock

noncomputable section
namespace Transfer.Dynamic
open Theseus Logic Logic.Indexed Framework Framework.Automatic Library Library.Method Iris Iris.BI
local bi (IProp CppGF)

variable {s : Item} {m : Memory} {p : Program}

theorem comparable {q : Option Nat} (release : Disposable m false .int 1 q) :
    NullTest (baseAddress q) q.isNone := by
  cases q with
  | none => exact ⟨rfl,rfl,rfl⟩
  | some j =>
    obtain ⟨_,grant,_⟩ := release j rfl
    simp [NullTest,baseAddress,grant.nz]

theorem conjunction {i : Info} {l r : Expr} {u v : Bool}
    (lhs : Eval p l m (boolean u) m) (rhs : Eval p r m (boolean v) m) :
    Eval p (.binary i "&&" l r) m (boolean (u && v)) m := by
  intro k vs
  refine To.step (u := .live (.eval l :: .choose i [.eval r] [.push (.num 0)] :: k) vs m) rfl rfl ?_
  refine (lhs _ _).trans ?_
  cases u with
  | false => exact To.step (u := .live (.push (.num 0) :: k) vs m) rfl rfl (Segment.one rfl rfl)
  | true =>
    have take : To p (.live (.choose i [.eval r] [.push (.num 0)] :: k) (boolean true :: vs) m)
        (.live (.eval r :: k) vs m) := Segment.one rfl rfl
    exact take.trans (rhs k vs)

theorem observed (link : Header.Linked library p) (h : Live m s) :
    FieldEffect p covered.name (loc s.root) [] m m (covered.result s.model) 1 := by
  have eq : ∀ q : Hold, q.isSome = !(ref q).isNone := by intro q; cases q <;> rfl
  change FieldEffect p covered.name (loc s.root) [] m m
    (boolean (s.model.1.isSome && s.model.2.isSome)) 1
  rw [eq s.model.1,eq s.model.2]
  intro i order stack k vs given dispatch room
  have root := h.first.direct
  have receiver : Callable m shape.name (loc s.root) :=
    ⟨h.rt,root.mostDerived,root.checkCall (.inl rfl),root.recordName⟩
  have zero : (body shape.name (loc s.root) .none m).blocks[0]? = some none :=
    (prior (Array.getElem?_eq_some_iff.mp h.zero).choose).trans h.zero
  refine Definition.observe (d := test.link link) (t := .bool) rfl rfl receiver dispatch room given ?_
  refine conjunction (u := !(ref s.model.1).isNone) (v := !(ref s.model.2).isNone) ?_ ?_
  · refine NullTest.nonempty (comparable h.lower.ok) zero rfl (fun _ _ => rfl) ?_ (MethodBody.nullValue rfl)
    exact MemberSlot.read h.first (arg := .none) (localPtr := .none) trivial trivial (by intro e; cases e)
  · refine NullTest.nonempty (comparable h.upper.ok) zero rfl (fun _ _ => rfl) ?_ (MethodBody.nullValue rfl)
    exact MemberSlot.read h.last (arg := .none) (localPtr := .none) trivial trivial (by intro e; cases e)

theorem inspect (link : Header.Linked library p) : Class.Query p view covered := by
  constructor
  intro i l id pos arg a n _ room m γ k vs h name size _ rt ordinary
  change Live m a at h
  subst n
  refine Invocation.nullary (a := loc a.root) ?_ (Object.addressOf (Eval.cast (Eval.var name) (by decide) rfl) h.first.direct.address)
  apply OrdinaryEffect.unchanged (FieldEffect.ordinary (observed link h)) ordinary room rt
  iintro H
  isplitl []
  · ipureintro
    exact ⟨rfl,rfl,rfl,rt,paddedPatch h 1⟩
  iexact H

end Transfer.Dynamic
