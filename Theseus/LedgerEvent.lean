import Theseus.RollbackTrace

/-! The additional observations record instructions at the boundary of a
lifetime. Reservation and constructor entry are separate: arguments can
throw between them. The old adoption/automatic observation is included
verbatim. The new projection also sees explicit destruction. -/

namespace Theseus.Ledger
open RollbackTrace

inductive Event where
  | automatic (t : Ticket)
  | adopted (t : Ticket)
  | explicit (a : Addr) (g : Nat)
  | reserved (a : Addr) (g : Nat)
  | started (a : Addr) (g : Nat)
  | published (a : Addr) (g : Nat)
  | registered (t : Ticket) (member : Bool)
  | retired (a : Addr) (g : Nat)
  deriving Repr, DecidableEq

def Event.project : Event → Option RollbackTrace.Event
  | .automatic t => some (.entered t)
  | .adopted t => some (.adopted t)
  | _ => none

private def includeOld : RollbackTrace.Event → Event
  | .adopted t => .adopted t
  | .entered t => .automatic t

private def stamp (m : Memory) (a : Addr) (phase : Phase) (e : Addr → Nat → Event) :
    List Event :=
  match m.blocks[a.block]? with
  | some (some b) => if b.phase == phase then [e a b.generation] else []
  | _ => []

private def more : State → State → List Event
  | .live (.eval (.endClass _ id _) :: _) _ m, .live _ _ out =>
    match m.lookup id with
    | .ok (.loc a) => stamp out a .destroying .explicit
    | _ => []
  | .live (.eval (.placeClass ..) :: _) _ _, .live (.eval _ :: .commitClass _ key :: _) _ out =>
    stamp out key.addr .reserved .reserved
  | .live (.construct .. :: .commitClass _ key :: _) _ _, .live _ _ out
  | .live (.valueConstruct .. :: .commitClass _ key :: _) _ _, .live _ _ out =>
    stamp out key.addr .constructing .started
  | .live (.commitClass _ key :: _) _ _, .live _ _ out => stamp out key.addr .live .published
  | .live (.retireClass _ key :: _) _ _, .live _ _ out
  | .live (.finishClass _ key :: _) _ _, .live _ _ out => stamp out key.addr .ended .retired
  | .live (.register d (.loc a) :: _) _ _, .live _ _ out =>
    match out.blocks[a.block]? with
    | some (some b) => [.registered ⟨a, b.generation, d⟩ (b.storage == .member)]
    | _ => []
  | .live (.endObject (.loc a) :: _) _ m, .live _ _ _ =>
    match m.blocks[a.block]? with
    | some (some b) =>
      match b.ty with
      | some (.record _) => [.retired a b.generation]
      | _ => []
    | _ => []
  | _, _ => []

def observe (s t : State) : List Event :=
  (RollbackTrace.observe s t).map includeOld ++ more s t

private theorem stamp_project (m : Memory) (a : Addr) (ph : Phase) (e : Addr → Nat → Event)
    (h : ∀ g, (e a g).project = none) : (stamp m a ph e).filterMap Event.project = [] := by
  unfold stamp
  split
  · split <;> simp [h]
  · rfl

theorem observe_project (s t : State) :
    (observe s t).filterMap Event.project = RollbackTrace.observe s t := by
  have old (l : List RollbackTrace.Event) : (l.map includeOld).filterMap Event.project = l := by
    induction l with
    | nil => rfl
    | cons e es ih => cases e <;> simp only [List.map_cons, List.filterMap_cons, includeOld,
        Event.project, ih]
  have extra : (more s t).filterMap Event.project = [] := by
    unfold more
    split
    · split
      · exact stamp_project _ _ _ _ (fun _ => rfl)
      · rfl
    all_goals first
      | exact stamp_project _ _ _ _ (fun _ => rfl)
      | rfl
      | split <;> first | rfl | split <;> rfl
  rw [observe, List.filterMap_append, old, extra, List.append_nil]

inductive Walk (p : Program) (mode : Policy) : State → List Event → State → Prop where
  | refl : Walk p mode s [] s
  | cons : Step p mode s t → Walk p mode t w u → Walk p mode s (observe s t ++ w) u

variable {p : Program} {mode : Policy} {s t u : State} {v w : List Event}

theorem Walk.erase (h : Walk p mode s v t) :
    RollbackTrace.Walk p mode s (v.filterMap Event.project) t := by
  induction h with
  | refl => exact .refl
  | cons h _ ih => rw [List.filterMap_append, observe_project]; exact .cons h ih

theorem Walk.reaches (h : Walk p mode s w t) : Reaches p mode s t := h.erase.reaches

theorem Walk.trans (h : Walk p mode s v t) (rest : Walk p mode t w u) :
    Walk p mode s (v ++ w) u := by
  induction h with
  | refl => exact rest
  | cons h _ ih => rw [List.append_assoc]; exact .cons h (ih rest)

theorem Walk.single (h : Step p mode s t) : Walk p mode s (observe s t) t := by
  simpa using Walk.cons h Walk.refl

theorem of_reaches (h : Reaches p mode s t) : ∃ w, Walk p mode s w t := by
  induction h with
  | refl => exact ⟨[], .refl⟩
  | cons h _ ih =>
    obtain ⟨w, path⟩ := ih
    exact ⟨_, .cons h path⟩

end Theseus.Ledger
