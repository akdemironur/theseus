import Theseus.Library.Mini.Access
import Theseus.Library.Mini.Occupied
import Theseus.Library.ReclaimFrame

/-! The current receiver is a private scalar outside the vector, plan and
all owned allocations. Nested calls may retire slots and elements while
leaving this binding available in the continuing method. -/
namespace Theseus.Library.Mini
open Logic Logic.Indexed

structure Context (m : Memory) (s : Site) (q : State) : Prop where
  bound : ∃ j : Nat, m.lookup "this" = .ok (.loc ⟨j,0⟩) ∧ j ≠ 0 ∧ ¬q.touches s j ∧
    m.blocks[j]? = some (some (Method.self cls s.loc))

variable {m out : Memory} {s : Site} {q next : State} {r : Plan} {phase : Phase}
  {b : Budget} {d : Nat} {E : Nat → Prop}

theorem Context.enter (h : Context m s q) : Context m.enter s q := by
  obtain ⟨j,look,rest⟩ := h.bound
  exact ⟨j,look,rest⟩

theorem Context.keep (h : Context m s q) (step : Reclaim m out d (q.touches s) E)
    (subset : ∀ j, next.touches s j → q.touches s j) : Context out s next := by
  obtain ⟨j,look,nz,apart,present⟩ := h.bound
  have names : out.lookup "this" = m.lookup "this" := by simp only [Memory.lookup,step.scopes]
  exact ⟨j,names.trans look,nz,fun hit => apart (subset _ hit),
    (step.same _ (Array.getElem?_eq_some_iff.mp present).choose apart).trans present⟩

theorem Context.inside (h : Context m s q) (v : VectorAt m s next phase) :
    Inside m s next phase := by
  obtain ⟨j,look,nz,_,present⟩ := h.bound
  refine ⟨v,⟨j,0⟩,look,?_⟩
  simp only [Memory.load,Memory.element,Memory.storageAt,nz,present,↓reduceIte]
  rfl

theorem Ready.context (h : Ready m s q phase) : Context (localMem s .none m) s q := by
  have small := (Array.getElem?_eq_some_iff.mp h.layout.vector.direct.present).choose
  exact ⟨m.blocks.size,rfl,by omega,h.outside,
    by simp [localMem,Memory.enter,Method.frame,Method.Arg.attach]⟩

theorem Ready.enter (h : Ready m s q phase) : Ready m.enter s q phase :=
  h.extend (fun _ _ => rfl) h.runtime

theorem PlanAt.enter (h : PlanAt m r b) : PlanAt m.enter r b :=
  h.transport (fun _ _ _ => rfl) h.layout.direct.runtime

theorem PlanAt.vectorBody (h : PlanAt m r b) : PlanAt (localMem s .none m) r b :=
  h.transport (fun _ _ lt => Method.prior lt) (Method.runtime h.layout.direct.runtime)

theorem Ready.leaveBlock (h : Ready out s q phase) (rt : m.constantFloor = none) :
    Ready ⟨out.blocks,m.scopes⟩ s q phase :=
  h.extend (fun _ _ => rfl) rt

theorem PlanAt.leaveBlock (h : PlanAt out r b) (rt : m.constantFloor = none) :
    PlanAt ⟨out.blocks,m.scopes⟩ r b :=
  h.transport (fun _ _ _ => rfl) rt

theorem Ready.restore (h : Ready out s q phase) (rt : m.constantFloor = none)
    (free : ¬q.touches s m.blocks.size) : Ready (Method.restored m out) s q phase := by
  refine h.transport (out := Method.restored m out) ?_ rt
  intro j owned _
  have ne : m.blocks.size ≠ j := by rintro rfl; exact free owned
  simp [Method.restored,ne]

theorem PlanAt.restore (h : PlanAt out r b) (rt : m.constantFloor = none)
    (free : ¬r.owns m.blocks.size) : PlanAt (Method.restored m out) r b := by
  refine h.transport (out := Method.restored m out) ?_ rt
  intro j owned _
  have ne : m.blocks.size ≠ j := by rintro rfl; exact free owned
  simp [Method.restored,ne]

end Theseus.Library.Mini
