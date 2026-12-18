import Theseus.ScalarChoices

namespace Theseus.Scalar

/-! Traces of a single activation. Paths refer to the original occurrence,
not to the value passed on return. A child becomes a value in place, so the
paths of all its siblings are stable. Action semantics may be nondeterministic,
may change state, and can distinguish exceptions from faults in the error type. -/

inductive Edge where
  | arg | lhs | rhs
  deriving DecidableEq

abbrev Path := List Edge

def Context.path : Context → Path
  | .top => []
  | .under _ c => .arg :: c.path
  | .left _ c _ => .lhs :: c.path
  | .right _ _ c => .rhs :: c.path

/-- A pending occurrence need not be ready. A blocked right operand is
pending until its parent either admits it or short-circuits. -/
def Term.pending : Term → Path → Prop
  | .done _, _ => False
  | .one _ t, .arg :: p => t.pending p
  | .two _ l _, .lhs :: p => l.pending p
  | .two _ _ r, .rhs :: p => r.pending p
  | _, [] => True
  | _, _ => False

section
variable {any : Bool} {t : Term} {a : Action} {c : Context}

theorem Ready.pending (h : Ready any t a c) : t.pending c.path := by
  induction h with
  | atom | apply | combine | short => trivial
  | under _ ih | left _ ih | right _ _ ih => exact ih

/-- Normal return removes exactly the selected occurrence and every
descendant. This includes an unevaluated branch on a short circuit. -/
theorem Ready.fill_pending (h : Ready any t a c) (v : Value) (p : Path) :
    (c.fill v).pending p ↔ t.pending p ∧ ¬ c.path <+: p := by
  induction h generalizing p with
  | atom | apply | combine | short => simp [Context.fill, Context.path, Term.pending]
  | under _ ih | left _ ih | right _ _ ih =>
    rcases p with _ | ⟨(_ | _ | _), p⟩ <;>
      simp [Context.fill, Context.path, Term.pending, ih]

def Term.at? : Term → Path → Option Term
  | t, [] => some t
  | .one _ t, .arg :: p => t.at? p
  | .two _ l _, .lhs :: p => l.at? p
  | .two _ _ r, .rhs :: p => r.at? p
  | _, _ => none

/-- Every right edge on the path obeys its own sequencing gate, at
arbitrary depth. In particular an ordered join requires the completed
left value, and a logical join must demand evaluation of the right. -/
theorem Ready.right_gate (h : Ready any t a c)
    (atJoin : t.at? p = some (.two j l r)) (cross : c.path = p ++ .rhs :: q) :
    Allows any j l := by
  induction h generalizing p with
  | atom | apply | combine | short =>
    cases p <;> simp [Context.path] at cross
  | under _ ih | left _ ih =>
    rcases p with _ | ⟨(_ | _ | _), p⟩ <;> simp [Context.path] at cross
    exact ih atJoin cross
  | right gate _ ih =>
    rcases p with _ | ⟨(_ | _ | _), p⟩ <;> simp [Context.path] at cross
    · cases atJoin
      exact gate
    · exact ih atJoin cross

end

/-- A stopped activation has no return continuation. Unwinding and a
possible handler belong to its caller, outside this trace. -/
inductive Frame (ε : Type) where
  | active (t : Term)
  | stopped (reason : ε)

structure Event (ε : Type) where
  path : Path
  action : Action
  result : Except ε Value

abbrev Selection := Term → Action → Context → Prop
abbrev Effect (σ ε : Type) := σ → Action → Context → Except ε Value → σ → Prop

variable {σ ε : Type}

/-- An invocation is a single action at this level. Its body executes
inside the effect relation and must return before the context is filled. -/
inductive Move (choose : Selection) (act : Effect σ ε) :
    Frame ε → σ → Event ε → Frame ε → σ → Prop where
  | resume : choose t a c → act s a c (.ok v) u →
      Move choose act (.active t) s ⟨c.path, a, .ok v⟩ (.active (c.fill v)) u
  | abrupt : choose t a c → act s a c (.error reason) u →
      Move choose act (.active t) s ⟨c.path, a, .error reason⟩ (.stopped reason) u

/-- Includes all finite prefixes, also when an invoked body diverges. -/
inductive Trace (choose : Selection) (act : Effect σ ε) :
    Frame ε → σ → List (Event ε) → Frame ε → σ → Prop where
  | refl : Trace choose act start s [] start s
  | cons : Move choose act start s e mid u → Trace choose act mid u xs finish z →
      Trace choose act start s (e :: xs) finish z

variable {any : Bool} {choose pick : Selection} {act : Effect σ ε}
  {s u z : σ} {start mid finish : Frame ε} {e : Event ε} {xs ys : List (Event ε)}

theorem Trace.map (h : Trace choose act start s xs finish z)
    (valid : ∀ {t a c}, choose t a c → pick t a c) : Trace pick act start s xs finish z := by
  induction h with
  | refl => exact .refl
  | cons step _ ih =>
    cases step with
    | resume sel run => exact .cons (.resume (valid sel) run) ih
    | abrupt sel run => exact .cons (.abrupt (valid sel) run) ih

/-- Pointwise scheduler adequacy lifts without any determinism, progress
or purity hypothesis, preserving every event and both endpoint states. -/
theorem Trace.iff_of_ready (eq : ∀ {t a c}, choose t a c ↔ Ready any t a c) :
    Trace choose act start s xs finish z ↔ Trace (Ready any) act start s xs finish z :=
  ⟨fun h => h.map (fun sel => eq.mp sel), fun h => h.map (fun ready => eq.mpr ready)⟩

def Frame.pending : Frame ε → Path → Prop
  | .active t, p => t.pending p
  | .stopped _, _ => False

theorem Move.pending (h : Move (Ready any) act start s e mid u) : start.pending e.path := by
  cases h with
  | resume ready _ | abrupt ready _ => exact ready.pending

theorem Move.residual (h : Move (Ready any) act start s e mid u) (live : mid.pending p) :
    start.pending p ∧ ¬ e.path <+: p := by
  cases h with
  | resume ready _ => exact (ready.fill_pending _ _).mp live
  | abrupt => contradiction

/-- Every event belongs to an occurrence that was pending at entry. -/
theorem Trace.pending (h : Trace (Ready any) act start s xs finish z) (hit : e ∈ xs) :
    start.pending e.path := by
  induction h with
  | refl => contradiction
  | cons step _ ih =>
    rcases List.mem_cons.mp hit with rfl | later
    · exact step.pending
    · exact (step.residual (ih later)).1

theorem Trace.residual (h : Trace (Ready any) act start s xs finish z) (live : finish.pending p) :
    start.pending p ∧ ∀ event ∈ xs, ¬ event.path <+: p := by
  induction h with
  | refl => exact ⟨live, by simp⟩
  | cons step _ ih =>
    obtain ⟨remains, tail⟩ := ih live
    obtain ⟨original, outside⟩ := step.residual remains
    exact ⟨original, by simpa using And.intro outside tail⟩

theorem Trace.consumed (h : Trace (Ready any) act start s xs finish z) (hit : e ∈ xs) :
    ¬ finish.pending e.path :=
  fun live => (h.residual live).2 e hit (List.prefix_refl _)

/-- A parent never precedes a descendant. In particular the conversion
of a glvalue cannot precede the production of that glvalue. -/
theorem Trace.ordered (h : Trace (Ready any) act start s xs finish z) :
    xs.Pairwise (fun before later => ¬ before.path <+: later.path) := by
  induction h with
  | refl => exact .nil
  | cons step tail ih =>
    exact .cons (fun _ hit => (step.residual (tail.pending hit)).2) ih

theorem Trace.nodup (h : Trace (Ready any) act start s xs finish z) :
    (xs.map Event.path).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  exact h.ordered.imp (by
    intro x y apart eq
    apply apart
    rw [eq]
    exact List.prefix_refl _)

/-- A failed action closes the activation. No sibling, parent or later
action is possible after that event. -/
theorem Trace.abrupt_last
    (h : Trace choose act start s (xs ++ ⟨p, a, .error reason⟩ :: ys) finish z) :
    ys = [] ∧ finish = .stopped reason := by
  induction xs generalizing start s with
  | nil =>
    cases h with
    | cons step tail =>
      cases step
      cases tail with
      | refl => exact ⟨rfl, rfl⟩
      | cons next _ => cases next
  | cons _ _ ih =>
    cases h with
    | cons _ tail => exact ih tail

theorem trace_choices_iff :
    Trace (fun t a c => (a, c) ∈ choices any t) act start s xs finish z ↔
      Trace (Ready any) act start s xs finish z :=
  Trace.iff_of_ready mem_choices_iff

private theorem Term.pending_below {t node : Term} (atNode : t.at? p = some node)
    (live : t.pending (p ++ q)) : node.pending q := by
  induction p generalizing t with
  | nil =>
    simp only [Term.at?, Option.some.injEq] at atNode
    cases atNode
    exact live
  | cons edge _ ih =>
    cases t <;> cases edge <;> simp only [Term.at?, reduceCtorEq] at atNode
    all_goals exact ih atNode live

/-- A return can change the children of an ancestor, but it cannot change
that ancestor's sequencing discipline. -/
private theorem Ready.keeps_join (h : Ready any t a c)
    (atJoin : t.at? p = some (.two j l r)) (outside : ¬ c.path <+: p) (v : Value) :
    ∃ l' r', (c.fill v).at? p = some (.two j l' r') := by
  induction h generalizing p with
  | atom | apply | combine | short => simp [Context.path] at outside
  | under _ ih | left _ ih | right _ _ ih =>
    rcases p with _ | ⟨(_ | _ | _), p⟩ <;>
      simp [Term.at?, Context.fill, Context.path] at atJoin outside ⊢
    all_goals first | exact ih atJoin outside | exact ⟨_, _, atJoin⟩ | exact atJoin.1

/-- While the left subtree still contains pending work, the enclosing
ordered operator remains present and its right operand cannot run. -/
private def Gate (p : Path) (start : Frame ε) : Prop :=
  ∀ q, start.pending (p ++ .lhs :: q) →
    ∃ t j l r, start = .active t ∧ t.at? p = some (.two j l r) ∧ j.unordered = false

private theorem Gate.next (gate : Gate p start) (step : Move (Ready any) act start s e mid u) :
    Gate p mid := by
  intro q live
  obtain ⟨old, remains⟩ := step.residual live
  obtain ⟨t, j, l, r, rfl, atJoin, ordered⟩ := gate q old
  have outside : ¬ e.path <+: p := fun h => remains (h.trans (List.prefix_append _ _))
  cases step with
  | abrupt => contradiction
  | resume ready _ =>
    obtain ⟨_, _, kept⟩ := ready.keeps_join atJoin outside _
    exact ⟨_, _, _, _, rfl, kept, ordered⟩

private theorem Gate.blocks (gate : Gate p start) (step : Move (Ready any) act start s e mid u)
    (live : start.pending (p ++ .lhs :: q)) : e.path ≠ p ++ .rhs :: w := by
  obtain ⟨t, j, l, r, rfl, atJoin, ordered⟩ := gate q live
  have left : l.pending q := Term.pending_below (q := .lhs :: q) atJoin live
  intro cross
  cases step with
  | resume ready _ | abrupt ready _ =>
    cases ready.right_gate atJoin cross with
    | free => contradiction
    | ordered => contradiction

private theorem Gate.sequence (h : Trace (Ready any) act start s xs finish z) (gate : Gate p start) :
    xs.Pairwise (fun x y => ∀ q w, x.path = p ++ .rhs :: w → y.path ≠ p ++ .lhs :: q) := by
  induction h with
  | refl => exact .nil
  | cons step tail ih =>
    refine .cons ?_ (ih (gate.next step))
    intro y hit q w right left
    have live := (step.residual (tail.pending hit)).1
    rw [left] at live
    exact gate.blocks step live right

/-- For any ordered or logical operator, even nested under unsequenced
operators, all observed left events precede all observed right events. -/
theorem Trace.left_before_right (h : Trace (Ready any) act (.active t) s xs finish z)
    (atJoin : t.at? p = some (.two j l r)) (ordered : j.unordered = false) :
    xs.Pairwise (fun x y => ∀ q w, x.path = p ++ .rhs :: w → y.path ≠ p ++ .lhs :: q) :=
  Gate.sequence h (fun _ _ => ⟨_, _, _, _, rfl, atJoin, ordered⟩)

private theorem Ready.keeps_value (h : Ready any t a c)
    (atJoin : t.at? p = some (.two j (.done v) r)) (outside : ¬ c.path <+: p) (x : Value) :
    ∃ r', (c.fill x).at? p = some (.two j (.done v) r') := by
  induction h generalizing p with
  | atom | apply | combine | short => simp [Context.path] at outside
  | under _ ih | left _ ih | right _ _ ih =>
    rcases p with _ | ⟨(_ | _ | _), p⟩ <;>
      simp [Term.at?, Context.fill, Context.path] at atJoin outside ⊢
    all_goals first | exact ih atJoin outside | exact ⟨_, atJoin⟩ | rcases atJoin with ⟨rfl, rfl, rfl⟩
    all_goals first | exact ⟨rfl, rfl⟩ | cases ‹Ready any (.done v) _ _›

private theorem Ready.short_shape (h : Ready any t (.short j v) c) :
    ∃ r, t.at? c.path = some (.two j (.done v) r) ∧ j.demand v = false := by
  generalize eq : Action.short j v = a at h
  induction h <;> cases eq
  case short closed => exact ⟨_, rfl, closed⟩
  all_goals rename_i ih; exact ih rfl

private theorem Trace.closed_of_short
    (h : Trace (Ready any) act start s xs finish z)
    (hit : ⟨p, .short j v, result⟩ ∈ xs) (active : start = .active t)
    (atJoin : t.at? p = some (.two k (.done x) r)) : k.demand x = false := by
  induction h generalizing t r with
  | refl => contradiction
  | cons step tail ih =>
    cases active
    rcases List.mem_cons.mp hit with eq | later
    · cases step with
      | resume ready _ | abrupt ready _ =>
        cases eq
        obtain ⟨_, shape, closed⟩ := ready.short_shape
        rw [shape] at atJoin
        cases atJoin
        exact closed
    · obtain ⟨_, outside⟩ := step.residual (tail.pending later)
      cases step with
      | abrupt => exact False.elim (tail.pending later)
      | resume ready _ =>
        obtain ⟨_, kept⟩ := ready.keeps_value atJoin outside _
        exact ih later rfl kept

/-- If a join short-circuits, no event from its right subtree occurs
anywhere in the trace, including before the short-circuit event. -/
theorem Trace.short_circuit
    (h : Trace (Ready any) act (.active t) s xs finish z)
    (atJoin : t.at? p = some (.two k l r)) (ordered : k.unordered = false)
    (hit : ⟨p, .short j v, result⟩ ∈ xs) (event : e ∈ xs) :
    e.path ≠ p ++ .rhs :: w := by
  generalize active : Frame.active t = start at h
  induction h generalizing t l r with
  | refl => contradiction
  | cons step tail ih =>
    cases active
    intro cross
    rcases List.mem_cons.mp hit with eq | later
    · subst_vars
      rcases List.mem_cons.mp event with rfl | future
      · simp at cross
      · have outside := (step.residual (tail.pending future)).2
        rw [cross] at outside
        exact outside (List.prefix_append _ _)
    · have outside := (step.residual (tail.pending later)).2
      cases step with
      | abrupt => exact False.elim (tail.pending later)
      | resume ready _ =>
        rcases List.mem_cons.mp event with rfl | future
        · cases ready.right_gate atJoin cross with
          | free => contradiction
          | ordered demand =>
            obtain ⟨_, kept⟩ := ready.keeps_value atJoin outside _
            have closed := tail.closed_of_short later rfl kept
            rw [demand] at closed
            contradiction
        · obtain ⟨_, _, kept⟩ := ready.keeps_join atJoin outside _
          exact ih kept later future rfl cross

end Theseus.Scalar
