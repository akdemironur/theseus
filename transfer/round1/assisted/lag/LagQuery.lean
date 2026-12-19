import LagHeap
import TicketObserve

noncomputable section
namespace Transfer.Lag
open Theseus Logic Logic.Indexed Framework Framework.Automatic Library Library.Method Iris Iris.BI
local bi (IProp CppGF)

variable {s : Item} {m : Memory} {p : Program}

theorem observed (link : Header.Linked library p) (h : Live m s) :
    FieldEffect p ready.name (loc s.root) [] m m (ready.result s.model) 1 := by
  let q := ref s.model.1
  have result : ready.result s.model = boolean (if false then q.isNone else !q.isNone) := by
    simp only [ready, q, ref]
    cases s.model.1 <;> rfl
  rw [result]
  apply Pointer.observe false (test.link link) h.first rfl h.old.ok h.zero rfl rfl rfl (fun _ _ => rfl)
  · exact MemberSlot.read h.first (arg := .none) (localPtr := .none) trivial trivial (by intro eq; cases eq)
  · exact MethodBody.nullValue rfl

theorem paddedPatch (h : Live m s) : Patch ledger.book [s] [s] m (padded m 1) 1 := by
  have same : ∀ j, j < m.blocks.size → (padded m 1).blocks[j]? = m.blocks[j]? :=
    fun _ lt => Object.holes_at lt 1
  have zero := (same 0 (Array.getElem?_eq_some_iff.mp h.zero).choose).trans h.zero
  refine ⟨?_,Object.holes_size _ _,fun j lt _ => same j lt,fun _ h => .inl h,?_⟩
  · rintro a ha
    cases List.mem_singleton.mp ha
    exact h.keep (fun _ own => same _ (h.lt own)) zero h.rt
  · intro j b ge pres
    have lt := (Array.getElem?_eq_some_iff.mp pres).choose
    have holes := (Changes.holes m 1 (fun _ => False)).retired j ge lt
    cases pres.symm.trans holes

theorem inspect (link : Header.Linked library p) : Class.Query p view ready := by
  constructor
  intro i l id pos arg a n _ room m γ k vs h name size _ rt ordinary
  change Live m a at h
  subst n
  refine Invocation.nullary (a := loc a.root) ?_ (Object.addressOf (Eval.cast (Eval.var name) (by decide) rfl) h.first.direct.address)
  apply OrdinaryEffect.unchanged (FieldEffect.ordinary (observed link h)) ordinary room rt
  iintro H
  isplitl []
  · ipureintro
    exact ⟨rfl,rfl,rfl,rt,paddedPatch h⟩
  iexact H

end Transfer.Lag
