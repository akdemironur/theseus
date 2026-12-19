import DynamicRights
import TicketObserve

noncomputable section
namespace Transfer.Dynamic
open Theseus Logic Logic.Indexed Framework Framework.Automatic Library Library.Method Library.OneField
open Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {m : Memory} {a : Item}

theorem Ready.steady (h : Ready m a) (n : Nat) :
    Patch ledger.book [a] [a] m (padded m n) n := by
  have same := Changes.holes m n (fun _ => False)
  refine ⟨?_,same.size,fun _ lt _ => Object.holes_at lt n,fun _ w => .inl w,?_⟩
  · intro b mem
    obtain rfl := List.mem_singleton.mp mem
    apply h.transport _ (same.dead 0 h.zero) h.runtime
    intro j hj
    obtain ⟨_,active⟩ := h.present hj
    exact Object.holes_at (Array.getElem?_eq_some_iff.mp active).choose n
  intro j b lo live
  cases live.symm.trans (same.retired j lo (Array.getElem?_eq_some_iff.mp live).choose)

theorem observe (link : Header.Linked library p) (h : Ready m a) :
    FieldEffect p waiting.name (site a).loc [] m m (waiting.result a.model) 1 := by
  let q := point a
  have result : waiting.result a.model = boolean (if false then q.isNone else !q.isNone) := by
    simp only [waiting, q, point]
    cases a.model <;> rfl
  rw [result]
  apply Pointer.observe false (query.link link) h.access rfl h.lease h.zero
    rfl rfl rfl (fun _ _ => rfl)
  · exact h.access.read (arg := .none) (localPtr := .none) trivial trivial (by intro eq; cases eq)
  · exact MethodBody.nullValue rfl

theorem inspect (link : Header.Linked library p) : Class.Query p rep waiting := by
  constructor
  intro i l id pos arg a n _ room m γ k vs h loc size _ rt ordinary
  subst n
  change Ready m a at h
  refine Invocation.nullary (OrdinaryEffect.unchanged (FieldEffect.ordinary (observe link h)) ordinary
    room rt ?_) (Object.addressOf (Eval.cast (Eval.var loc) (by decide) rfl) h.access.direct.address)
  iintro H
  iframe H
  ipureintro
  exact ⟨rfl,rfl,rfl,rt,h.steady 1⟩

theorem retire (link : Header.Linked library p) (h : Ready m a)
    (room : m.blocks.size + 1 ≤ 2^31) :
    Dispose p shape.dtor (.loc (site a).loc) m
      (ScalarMember.result m (site a) (.ptr .int) (ptr a) (point a))
      [.entered ⟨(site a).loc,0,shape.dtor⟩] := by
  apply ScalarMember.finalizer (final.link link) h.live h.lease rfl rfl rfl room
  refine MethodBody.delete (h.live.retained h.lease) (fun _ => rfl) ?_
    (MethodBody.fall rfl (of_decide_eq_true rfl))
  exact h.live.enter.read (arg := .none) (localPtr := .none) trivial trivial (by intro eq; cases eq)

theorem discharge (link : Header.Linked library p) : ledger.Destructor p := by
  intro m γ k vs a h room
  change Ready m a at h
  have expired := h.live.discharge h.lease
  refine expired.revoke (retire link h room) h.runtime h.cover .rfl ?_
  iintro -
  ipureintro
  refine ⟨rfl,expired.scopes,expired.size,?_,expired.runtime h.runtime,
    fun j lt ne => expired.other j lt (mt inside.mpr ne),
    fun _ mem => expired.expired _ (inside.mp mem),expired.holes⟩
  have lt := (Array.getElem?_eq_some_iff.mp h.zero).choose
  refine (expired.other 0 lt ?_).trans h.zero
  intro mem
  obtain ⟨_,someBlock⟩ := h.present (inside.mpr mem)
  cases someBlock.symm.trans h.zero

end Transfer.Dynamic
