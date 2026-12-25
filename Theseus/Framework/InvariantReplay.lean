import Theseus.Framework.InvariantProof

/-! Site-local replay. A search result remains tied to the selected
definition, exact operation order, guard, binder IDs, limits and path.
Unknown stages keep the full residual obligation available. -/
namespace Theseus.Framework.Invariant
open Recurrence

variable {α : Type} {d : Task} {s : Script} {c : Int} {a : View Nat}
  {p : Program} {fn : Definition p} {site : VC.LoopSite fn}
  {occ : Occurrence} {pos : Nat} {source : Candidate} {b : Budget}

def SafeTrace (d : Task) : Nat → View Nat → Prop
  | 0, _ => True
  | fuel+1, state => d.enabled state = true →
      d.pair.Safe state.point ∧ SafeTrace d fuel (d.next state)

private theorem validWalk {fuel : Nat} (r : Reach d a) (verify : SafeTrace d fuel a) :
    ∀ e ∈ walk d fuel a, e.Legal d := by
  induction fuel generalizing a with
  | zero => simp [walk]
  | succ n ih =>
    intro e mem
    cases go : d.enabled a with
    | false =>
      simp [walk,go] at mem
      subst e
      exact ⟨r,go⟩
    | true =>
      have ok := verify go
      simp [walk,go] at mem
      rcases mem with rfl|tail
      · exact ⟨r,go,ok.1,rfl⟩
      exact ih (.more r go ok.1) ok.2 e tail

theorem support (ok : SafeTrace d 4 (seed d)) : Supported d := by
  intro e mem
  rcases List.mem_cons.mp mem with rfl|tail
  · exact rfl
  exact validWalk .start ok _ tail

def initial (d : Task) (n : Nat) (xs : List α) : View α :=
  match d.form with
  | .interval => scalar n 0 ⟨0,0⟩
  | .reverse => chains xs xs [] ⟨0,0⟩

theorem Laws.start [DecidableEq α] (laws : Laws d s c) (n : Nat) (xs : List α) :
    s.Holds d (initial d n xs) := by
  apply laws.write
  · intro form; simp [initial,form,chains]
  · have pos := laws.parameters.1
    cases form : d.form <;> constructor
    · constructor <;> simp [initial,form,scalar]
    · simp only [Shape,initial,form,scalar]
      omega
    · constructor <;> simp [initial,form,chains]
    · simp [Shape,initial,form,chains]

/-- The user supplies the mathematical model and its domain. The
three-element witness must belong to it. The induction theorem itself
does not assume any traces or bounds on the number of iterations. -/
structure Replay {p : Program} {fn : Definition p} (site : VC.LoopSite fn)
    (occ : Occurrence) (pos : Nat) (source : Candidate) (d : Task)
    (budget : Budget) (s : Script) (c : Int) : Prop where
  bound : Bound site occ pos source
  guard : task source = .ok d
  within : budget.allowed = true
  trace : Supported d
  chosen : suggest d budget = s
  coefficient : s.coefficient = some c
  checked : check d s c = true

theorem Replay.laws (h : Replay site occ pos source d b s c) : Laws d s c := certified h.checked

theorem Replay.rejected {atom : Atom} (h : Replay site occ pos source d b s c)
    (tried : atom ∈ (pool d).take (min b.atoms 128)) (gone : atom ∉ s.atoms) :
    ∃ e ∈ probes d, e.Legal d ∧ atom.test d e.point = false := by
  rw [← h.chosen] at gone
  exact refuted h.trace tried gone

theorem Replay.advance [DecidableEq α] (h : Replay site occ pos source d b s c) {a : View α}
    (holds : s.Holds d a) (model : Model d a) (yes : d.enabled a = true) :
    s.Holds d (d.next a) ∧ s.measure (d.next a) < s.measure a :=
  h.laws.advance holds model yes

def Replay.origin (h : Replay site occ pos source d b s c) :
    Occurrence.At p occ fn.key fn.signature pos (.stmt source.loop) := h.bound.origin

/-- Search and certification share the same exact site and policy.
The explicit Plan.run entry point remains available on any residual. -/
structure Result {p : Program} {fn : Definition p} (site : VC.LoopSite fn)
    (occ : Occurrence) (pos : Nat) (source : Candidate) (d : Task) (budget : Budget) where
  script : Script
  c : Int
  replay : Replay site occ pos source d budget script c

def infer (bound : Bound site occ pos source) (kind : task source = .ok d)
    (safe : SafeTrace d 4 (seed d)) (budget : Budget := {}) :
    Except (List String) (Result site occ pos source d budget) :=
  let s := suggest d budget
  let residual := Except.error [occ.render,fn.key,reprStr (issues d budget s),
    "provide the explicit validity, rank and transition proofs to Plan.run"]
  if within : budget.allowed = true then
    match choice : s.coefficient with
    | none => residual
    | some c =>
      if accept : check d s c = true then
        .ok ⟨s,c,bound,kind,within,support safe,rfl,choice,accept⟩
      else residual
  else residual

inductive Stage
  | initiation
  | preservation
  | final
  deriving Repr

private def Event.stage : Event → Stage
  | .enter _ => .initiation
  | .move .. => .preservation
  | .leave _ => .final

def describe (d : Task) (b : Budget) (o : Occurrence) : String :=
  let result := suggest d b
  let tryAtoms := (pool d).take (min b.atoms 128)
  let tryRanks := (ranks d).take (min b.ranks 32)
  let decisions := tryAtoms.map fun atom =>
    let e := (probes d).find? (Event.bad d atom)
    let message := match e with
      | some event => s!"{repr event.stage} at k={event.point.tick}"
      | none => "requires induction"
    s!"{repr atom} {message}"
  let choices := tryRanks.map fun r =>
    match (probes d).find? (Event.stuck r) with
    | some e => s!"{repr r} stalled at k={e.point.tick}"
    | none => s!"{repr r} requires universal decrease"
  String.intercalate "\n" ([s!"{o.render} x={d.pair.x} y={d.pair.y} " ++
    s!"cap={repr b} tried={tryAtoms.length}/{tryRanks.length}"] ++ decisions ++ choices ++
    [s!"proposed {repr result}",s!"residuals {repr (issues d b result)}"])

end Theseus.Framework.Invariant
