import Theseus.Library.Concurrent.Machine
import Theseus.Library.Concurrent.RaceHB

/-! Every reachable scheduler prefix projects to an ordered access log.
All ordinary instructions are conservatively treated as conflicting
accesses. Uncontended suffixes use the original sequential relation. -/
namespace Theseus.Library.Concurrent

variable {O A : Type} {p : Program} {c : Source O A} {f : Interface O A}
  {s r : Pool O A} {t : Bool} {u b : State} {m : Memory}
  {g k : Machine O A} {h : Log O A} {es : List Race.Event}

private theorem start_stage {a b : Round} (go : a.Start t b) :
    a.stage t = .pending ∧ b.stage = fun i => if i = t then .active else a.stage i := by
  cases go <;> exact ⟨rfl,funext (by intro i; cases i <;> rfl)⟩

private theorem join_stage {a b : Round} (go : a.Join t b) :
    a.stage t = .active ∧ b.stage = fun i => if i = t then .joined else a.stage i := by
  cases go <;> exact ⟨rfl,funext (by intro i; cases i <;> rfl)⟩

theorem Tick.race (step : Tick p f s r) (ok : Race.Trace s.events s.control) :
    Race.Trace r.events r.control := by
  cases step with
  | @start t r go =>
    have eq : (s.start t r).control = s.control.set t .active :=
      congrArg (fun g => Race.Control.mk g s.owner) (start_stage go).2
    rw [eq]
    exact ok.snoc (.start (start_stage go).1)
  | @join t r go _ free =>
    have eq : (s.join t r).control = s.control.set t .joined :=
      congrArg (fun g => Race.Control.mk g s.owner) (join_stage go).2
    rw [eq]
    exact ok.snoc (.join (join_stage go).1 free)
  | call | ret => exact ok
  | lock active _ free _ => exact ok.snoc (.lock active free)
  | instruction held _ _ => exact ok.snoc (.access held)
  | unlock held _ _ _ => exact ok.snoc (.unlock held)

def Machine.events : Machine O A → List Race.Event
  | .boot _ | .setup _ => []
  | .running s => s.events
  | .finish _ es _ => es

def Machine.control : Machine O A → Race.Control
  | .boot _ | .setup _ => .initial
  | .running s => s.control
  | .finish .. => ⟨Round.done.stage,none⟩

theorem Advance.race (step : Advance p c g k) (ok : Race.Trace g.events g.control) :
    Race.Trace k.events k.control := by
  cases step with
  | boot | prepare | finish => exact ok
  | ready => exact Race.Trace.nil.snoc (.before (fun _ => rfl))
  | running run => exact run.race ok
  | @joined s _ done free _ =>
    have q : Race.Trace s.events s.control := ok
    unfold Pool.control at q
    rw [done,free] at q
    exact q.snoc (.after (fun _ => rfl))

theorem Path.ordered (path : Path p c (.boot u) k) : Race.Trace k.events k.control := by
  generalize src : Machine.boot (O := O) (A := A) u = g at path
  induction path with
  | refl => subst_vars; exact .nil
  | snoc _ run ih => exact run.race ih

theorem Path.raceFree (path : Path p c (.boot u) k) : ¬Race.DataRace k.events :=
  path.ordered.raceFree

/-- A competing call can neither take the mutex nor supply an instruction
while someone else owns the guard. -/
theorem Pool.blocked_excludes (blocked : s.blocked t) :
    s.owner ≠ none ∧ s.owner ≠ some t := by
  rw [blocked.2.2]
  cases t <;> decide

theorem Tick.owner_step (step : Tick p f s r) (held : s.owner = some t)
    (still : r.owner = some t) : r.current = s.current ∨ Step p .all s.current r.current := by
  cases step with
  | instruction _ _ real => exact .inr real
  | lock _ _ free _ => rw [free] at held; contradiction
  | unlock => cases still
  | _ => exact .inl rfl

theorem Tick.ordinary {i code vs} (held : s.owner = some t)
    (current : s.current = .live (i :: code) vs m) (step : Step p .all s.current b) :
    Tick p f s (s.access t b) := .instruction held current step

theorem finish_iff :
    Advance p c (.finish h es u) (.finish h es b) ↔ Step p .all u b :=
  ⟨fun step => by cases step with | finish run => exact run, Advance.finish⟩

theorem Path.tail (path : Path p c g (.finish h es u)) (rest : Reaches p .all u b) :
    Path p c g (.finish h es b) := by
  induction rest with
  | refl => exact path
  | cons step _ ih => exact ih (path.snoc (.finish step))

private theorem extend (path : Reaches p .all u b) {z} (last : Step p .all b z) : Reaches p .all u z := by
  induction path with
  | refl => exact .cons last .refl
  | cons next _ ih => exact .cons next (ih last)

theorem Path.sequential (path : Path p c (.finish h es u) k) :
    ∃ b, k = .finish h es b ∧ Reaches p .all u b := by
  generalize src : Machine.finish h es u = g at path
  induction path with
  | refl => exact ⟨u,src.symm,.refl⟩
  | snoc _ step ih =>
    obtain ⟨v,rfl,path⟩ := ih
    cases step with
    | finish last => exact ⟨_,rfl,extend path last⟩

end Theseus.Library.Concurrent
