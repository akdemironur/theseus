import Theseus.RepairChoiceArms
import Theseus.CoreSafety

namespace Theseus.CoreLife.Repair.Choice
open Ledger
open scoped Theseus.CoreLife.Repair

theorem arms_handler (body : Stmt) (g : Nat) :
    outgoing (withHandler body) (fork g).state = [(arm g true).state,(arm g false).state] := by
  local_eq

theorem arms (xs : List Bool) (g : Nat) :
    outgoing (input xs) (fork g).state = [(arm g true).state,(arm g false).state] :=
  arms_handler (steps xs) g

theorem arms_ne (g : Nat) : (arm g true).state ≠ (arm g false).state := by
  simp [arm]

theorem fork_step (g : Nat) (b : Bool) :
    (fork g).next checks (arm g b).state = some (arm g b) := by
  local_eq

theorem fork_ok (g : Nat) : (fork g).ok checks = true :=
  Bool.and_eq_true_iff.mpr ⟨by local_eq, atRoot (by local_eq)⟩

theorem fork_edge_handler (body : Stmt) (g : Nat) (b : Bool) :
    Step (withHandler body) .all (fork g).state (arm g b).state := by
  apply mem_outgoing.mp
  rw [arms_handler]
  cases b <;> simp

theorem fork_edge (xs : List Bool) (g : Nat) (b : Bool) :
    Step (input xs) .all (fork g).state (arm g b).state :=
  fork_edge_handler (steps xs) g b

theorem fork_cases_handler (body : Stmt) (g : Nat) {w : List Event} {o : Outcome}
    (path : Walk (withHandler body) .all (fork g).state w (.final o)) :
    ∃ b, Walk (withHandler body) .all (arm g b).state w (.final o) := by
  have split : ∀ t, Step (withHandler body) .all (fork g).state t → ∃ b, t = (arm g b).state := by
    intro t st
    have mem := mem_outgoing.mpr st
    rw [arms_handler] at mem
    rcases List.mem_cons.mp mem with h | h
    · exact ⟨true,h⟩
    · exact ⟨false,List.mem_singleton.mp h⟩
  generalize e : (fork g).state = s at path
  cases path with
  | refl => cases e
  | cons st tail =>
    subst s
    obtain ⟨b,rfl⟩ := split _ st
    exact ⟨b,tail⟩

theorem fork_cases (xs : List Bool) (g : Nat) {w : List Event} {o : Outcome}
    (path : Walk (input xs) .all (fork g).state w (.final o)) :
    ∃ b, Walk (input xs) .all (arm g b).state w (.final o) :=
  fork_cases_handler (steps xs) g path

def failedCtorEvents (g : Nat) : List Event :=
  [.started address (g+1),.retired address (g+1)] ++ finalEvents (g+1)

def remaining (g : Nat) (left : Bool) : List Event :=
  if left then successEvents g else failedCtorEvents g

def endpoint (g : Nat) (left : Bool) : Point :=
  if left then done g else repaired g

def result (left : Bool) : Outcome := .normal (if left then 0 else 1)
def trace (xs : List Bool) (left : Bool) := shared xs ++ remaining xs.length left

theorem branch_handler (body : Stmt) (g : Nat) (left : Bool) :
    Straight (withHandler body) (arm (g+1) left) (remaining g left) (endpoint g left) := by
  cases left with
  | false =>
    exact (arguments_handler body (g+1) false).trans ((failCtor_handler body g).trans (repaired_success_handler body g))
  | true => exact (arguments_handler body (g+1) true).trans (succeed_handler body g)

theorem branch (xs : List Bool) (g : Nat) (left : Bool) :
    Straight (input xs) (arm (g+1) left) (remaining g left) (endpoint g left) :=
  branch_handler (steps xs) g left

theorem finished (g : Nat) (b : Bool) :
    (endpoint g b).state = .final (result b) := by cases b <;> rfl

theorem closed_fork (body : Stmt) (g : Nat) :
    Closed checks (withHandler body) (fork (g+1)) := by
  refine Region.fork (fork_ok _) ?_
  intro t mem
  rw [arms_handler] at mem
  have useArm (b : Bool) : Closed checks (withHandler body) (arm (g+1) b) :=
    (branch_handler body g b).closed (by cases b <;> rfl) (finished _ b)
  rcases List.mem_cons.mp mem with eq | eq
  · subst t
    exact ⟨_, fork_step _ true, useArm true⟩
  · obtain rfl := List.mem_singleton.mp eq
    exact ⟨_, fork_step _ false, useArm false⟩

theorem accepted (xs : List Bool) : Accepted (input xs) :=
  ⟨syntax_ok xs,(common xs).chart.thenRegion (closed_fork _ _)⟩

theorem witness (xs : List Bool) (b : Bool) :
    Walk (input xs) .all (initial (input xs)) (trace xs b) (.final (result b)) := by
  have tail := (branch xs xs.length b).path
  rw [finished] at tail
  exact (common xs).path.trans (.cons (fork_edge xs _ b) tail)

theorem exact (xs : List Bool) (w : List Event) (o : Outcome) :
    Walk (input xs) .all (initial (input xs)) w (.final o) ↔
      ∃ b, w = trace xs b ∧ o = result b := by
  constructor
  · intro path
    obtain ⟨v,rfl,suffix⟩ := (common xs).through path
    obtain ⟨b,h⟩ := fork_cases xs _ suffix
    obtain ⟨rfl,rfl⟩ := ((branch xs xs.length b).exact (finished _ _)).mp h
    exact ⟨b,rfl,rfl⟩
  · rintro ⟨b,rfl,rfl⟩
    exact witness xs b

theorem distinct (xs : List Bool) : trace xs true ≠ trace xs false := by
  intro h
  have same := List.append_cancel_left h
  simp [remaining,failedCtorEvents,successEvents] at same

private theorem failed_counts (g : Nat) (xs : List Bool) :
    reservations (failedEvents g xs) address = xs.length ∧
    (failedEvents g xs).filterMap Event.entry = [] ∧
    (failedEvents g xs).filterMap Event.publication = [] := by
  induction xs generalizing g with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons _ xs ih =>
    obtain ⟨count,noEntry,noPublication⟩ := ih (g+1)
    exact ⟨congrArg Nat.succ count,noEntry,noPublication⟩

/-- Count every reserved generation, including every argument failure and
the constructor failure on the right-first path. Only the first and last
generations of x publish and enter destruction. -/
theorem counted {xs : List Bool} {w : List Event} {o : Outcome}
    (path : Walk (input xs) .all (initial (input xs)) w (.final o)) :
    ∃ g, ((o = .normal 0 ∧ g = xs.length + 1) ∨ (o = .normal 1 ∧ g = xs.length + 2)) ∧
      reservations w address = g ∧
      w.filterMap Event.publication = [(address,0),(address,g)] ∧
      w.filterMap Event.entry = [(address,0),(address,g)] := by
  obtain ⟨left,rfl,rfl⟩ := (exact _ _ _).mp path
  obtain ⟨count,noEntry,noPublication⟩ := failed_counts 0 xs
  unfold reservations at count ⊢
  simp only [trace, shared, List.filterMap_append, List.filter_append, List.length_append,
    count, noEntry, noPublication]
  cases left
  · refine ⟨xs.length+2,.inr ⟨rfl,rfl⟩,?_⟩
    exact ⟨by change 0 + (xs.length + 1) + 1 = xs.length + 2; omega, rfl, rfl⟩
  · refine ⟨xs.length+1,.inl ⟨rfl,rfl⟩,?_⟩
    exact ⟨by change 0 + (xs.length + 1) + 0 = xs.length + 1; omega, rfl, rfl⟩

theorem competing_repairs (xs : List Bool) :
    Accepted (input xs) ∧
    (∀ {w s}, Walk (input xs) .all (initial (input xs)) w s → SafeCut (input xs) w s) ∧
    trace xs true ≠ trace xs false ∧
    Walk (input xs) .all (initial (input xs)) (trace xs true) (.final (.normal 0)) ∧
    Walk (input xs) .all (initial (input xs)) (trace xs false) (.final (.normal 1)) :=
  ⟨accepted xs, (accepted xs).safety, distinct xs, witness xs true, witness xs false⟩

end Theseus.CoreLife.Repair.Choice
