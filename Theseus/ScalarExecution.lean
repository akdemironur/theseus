import Theseus.Explore
import Theseus.ScalarTrace

namespace Theseus.Scalar

/-! Refinement at the boundary of a single scalar activation. A segment
may contain ordinary program steps, including calls with local handlers.
The active scalar continuation must stay strictly below those steps. -/

inductive Segment (p : Program) (c : Context) (k : Code) : State → State → Prop where
  | refl : Segment p c k s s
  | step : Step p .all (.live (cmd :: (prefixCode ++ .resumeScalar c :: k)) vs m) s →
      Segment p c k s u →
      Segment p c k (.live (cmd :: (prefixCode ++ .resumeScalar c :: k)) vs m) u

theorem Segment.reaches (h : Segment p c k s u) : Reaches p .all s u := by
  induction h with
  | refl => exact .refl
  | step hs _ ih => exact .cons hs ih

/-- Action segments cannot continue through a pending result. -/
theorem Segment.at_return
    (h : Segment p c k (.live (.resumeScalar c :: k) vs m) u) :
    u = .live (.resumeScalar c :: k) vs m := by
  generalize hs : State.live (.resumeScalar c :: k) vs m = s at h
  cases h with
  | refl => rfl
  | step =>
    simp only [State.live.injEq, List.cons.injEq] at hs
    have := congrArg List.length hs.1.2
    simp at this
    omega

inductive Stop where
  | final (o : Outcome)
  | raised (ex : ExceptionObject) (c : Context) (scratch : Stack)

def Stop.state (k : Code) (m : Memory) : Stop → State
  | .final o => .final o
  | .raised ex c scratch => .live (.propagate ex :: .resumeScalar c :: k) scratch m

/-- A raised exception can take exactly the same next steps as it would
after throwing away the suspended expression. This includes termination
and cleanup as well as immediately entering a handler. -/
theorem raised_iff :
    Step p mode (.live (.propagate ex :: .resumeScalar c :: k) vs m) out ↔
    Step p mode (.live (.propagate ex :: k) vs m) out := by
  constructor <;> intro h <;> cases h with
  | unwindCleanup h => exact .unwindCleanup h
  | catchException h => exact .catchException h
  | terminate h => exact .terminate h

/-- No purity or termination assumption on calls. Only finite segments
with an actual return, propagating exception or final outcome are events. -/
inductive Performs (p : Program) (k : Code) (vs : Stack) :
    Memory → Action → Context → Except Stop Value → Memory → Prop where
  | returned : Segment p c k (launch k vs m (a,c))
      (.live (.resumeScalar c :: k) (v :: vs) m') →
      Performs p k vs m a c (.ok v) m'
  | raised : Segment p c k (launch k vs m (a,c))
      (.live (.propagate ex :: .resumeScalar c :: k) scratch m') →
      Performs p k vs m a c (.error (.raised ex c scratch)) m'
  | final : Segment p c k (launch k vs m (a,c)) (.final o) →
      Performs p k vs m a c (.error (.final o)) m

/-- The two ways to reach the scheduler are initial decomposition and
successful return from a child. A stopped region is only an endpoint. -/
inductive Boundary (p : Program) (k : Code) (vs : Stack) :
    Frame Stop → Memory → State → Prop where
  | entry : Region p i op l r t → Boundary p k vs (.active t) m
      (.live (.eval (.binary i op l r) :: k) vs m)
  | result : Boundary p k vs (.active (c.fill v)) m
      (.live (.resumeScalar c :: k) (v :: vs) m)
  | stop : Boundary p k vs (.stopped why) m (why.state k m)

theorem Boundary.select (b : Boundary p k vs (.active t) m s)
    (h : Ready true t a c) : Step p .all s (launch k vs m (a,c)) := by
  cases b with
  | entry region => exact .scalarOrder rfl region h
  | result => exact .scalarNext rfl h

/-- Exact characterization at every resumption point, including the
deterministic edge. No legacy operand scheduling applies at such a site. -/
theorem resume_step_iff :
    Step p .all (.live (.resumeScalar c :: k) (v :: vs) m) out ↔
    (∃ w, c.fill v = .done w ∧ out = .live k (w :: vs) m) ∨
      ∃ a d, Ready true (c.fill v) a d ∧ out = launch k vs m (a,d) := by
  constructor
  · intro h
    cases h with
    | resumeScalar h =>
      cases h with
      | done hd => exact .inl ⟨_, hd, rfl⟩
      | next hr => exact .inr ⟨_, _, hr.all, rfl⟩
    | scalarNext _ hr => exact .inr ⟨_, _, hr, rfl⟩
  · rintro (⟨_, hd, rfl⟩ | ⟨_, _, hr, rfl⟩)
    · exact .resumeScalar (.done hd)
    · exact .scalarNext rfl hr

theorem resume_successors_iff :
    out ∈ (successors p arity (.live (.resumeScalar c :: k) (v :: vs) m)).1 ↔
    (∃ w, c.fill v = .done w ∧ out = .live k (w :: vs) m) ∨
      ∃ a d, Ready true (c.fill v) a d ∧ out = launch k vs m (a,d) := by
  rw [← resume_step_iff]
  exact ⟨successors_sound _ _ _ _, successors_complete _ _ _ _ (by simp [successors, choiceArity])⟩

theorem Move.realize (move : Move (Ready true) (Performs p k vs) start m e ending m')
    (b : Boundary p k vs start m s) :
    ∃ u, Reaches p .all s u ∧ Boundary p k vs ending m' u := by
  cases move with
  | resume pick performed =>
    cases performed with
    | returned seg => exact ⟨_, .cons (b.select pick) seg.reaches, .result⟩
  | abrupt pick performed =>
    cases performed with
    | final seg | raised seg => exact ⟨_, .cons (b.select pick) seg.reaches, .stop⟩

theorem Trace.realize (h : Trace (Ready true) (Performs p k vs) start m xs ending m')
    (b : Boundary p k vs start m s) :
    ∃ u, Reaches p .all s u ∧ Boundary p k vs ending m' u := by
  induction h generalizing s with
  | refl => exact ⟨_, .refl, b⟩
  | cons move _ ih =>
    obtain ⟨_, first, next⟩ := move.realize b
    obtain ⟨_, rest, last⟩ := ih next
    exact ⟨_, first.trans rest, last⟩

theorem Trace.returned (region : Region p i op l r t)
    (h : Trace (Ready true) (Performs p k vs) (.active t) m xs (.active (.done v)) m') :
    Reaches p .all (.live (.eval (.binary i op l r) :: k) vs m) (.live k (v :: vs) m') := by
  obtain ⟨u, path, last⟩ := h.realize (.entry region)
  generalize he : Term.done v = w at last
  cases last with
  | entry region => cases region.2.1; contradiction
  | result => exact path.trans (.cons (.resumeScalar (.done he.symm)) .refl)

theorem Trace.stopped (region : Region p i op l r t)
    (h : Trace (Ready true) (Performs p k vs) (.active t) m xs (.stopped why) m') :
    Reaches p .all (.live (.eval (.binary i op l r) :: k) vs m) (why.state k m') := by
  obtain ⟨_, path, last⟩ := h.realize (.entry region)
  cases last
  exact path

end Theseus.Scalar
