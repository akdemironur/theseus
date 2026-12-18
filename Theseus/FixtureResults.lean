import Theseus.FixtureCertificates
import Theseus.FixtureAccess

/-! Exact consequences over the original unrestricted Step relation. These
theorems have no fuel, node, arity or schedule assumptions. -/

namespace Theseus.Fixture

variable {p : Program} {expected : List Result} {arity n : Nat}

theorem ledger_of_checks (ok : checks p arity n expected = true)
    (v : List Ledger.Event) (o : Outcome) :
    Ledger.Walk p .all (initial p) v (.final o) ↔
      ∃ w, (w, o) ∈ expected ∧ w.filterMap Fact.event = v := by
  constructor
  · intro h
    obtain ⟨w, path, eq⟩ := of_ledger h
    exact ⟨w, (exact_of_checks ok w o).mp path, eq⟩
  · rintro ⟨w, mem, rfl⟩
    exact ((exact_of_checks ok w o).mpr mem).erase

theorem outcomes_of_checks (ok : checks p arity n expected = true) (o : Outcome) :
    OutcomeOf p o ↔ ∃ w, (w, o) ∈ expected := by
  constructor
  · rintro ⟨_, reached, final⟩
    cases final
    obtain ⟨v, path⟩ := Ledger.of_reaches reached
    obtain ⟨w, mem, _⟩ := (ledger_of_checks ok v o).mp path
    exact ⟨_, mem⟩
  · rintro ⟨w, mem⟩
    exact ⟨_, ((exact_of_checks ok w o).mpr mem).erase.reaches, .done⟩

theorem retry_exact (w : List Fact) (o : Outcome) :
    Walk retry (initial retry) w (.final o) ↔
      (w = straight true ∧ o = .normal 123) ∨ (w = repaired ∧ o = .normal 1425) := by
  simp [exact_of_checks retry_check, retrySet]

theorem ordered_exact (w : List Fact) (o : Outcome) :
    Walk ordered (initial ordered) w (.final o) ↔ w = straight true ∧ o = .normal 123 := by
  simp [exact_of_checks ordered_check, orderedSet]

theorem escape_exact (w : List Fact) (o : Outcome) :
    Walk escape (initial escape) w (.final o) ↔
      (w = straight true ∧ o = .normal 123) ∨ (w = interrupted ∧ o = termination) := by
  simp [exact_of_checks escape_check, escapeSet]

theorem gap_exact (w : List Fact) (o : Outcome) :
    Walk gap (initial gap) w (.final o) ↔
      (w = straight false ∧ o = .normal 123) ∨ (w = unrepaired ∧ o = diagnostic) := by
  simp [exact_of_checks gap_check, gapSet]

def ledger (w : List Fact) := w.filterMap Fact.event

theorem retry_ledger (v : List Ledger.Event) (o : Outcome) :
    Ledger.Walk retry .all (initial retry) v (.final o) ↔
      (v = ledger (straight true) ∧ o = .normal 123) ∨
      (v = ledger repaired ∧ o = .normal 1425) := by
  simp [ledger_of_checks retry_check, retrySet, ledger, or_and_right, exists_or, and_assoc]
  simp [eq_comm, and_comm]

theorem ordered_ledger (v : List Ledger.Event) (o : Outcome) :
    Ledger.Walk ordered .all (initial ordered) v (.final o) ↔
      v = ledger (straight true) ∧ o = .normal 123 := by
  simp [ledger_of_checks ordered_check, orderedSet, ledger, and_assoc]
  simp [eq_comm, and_comm]

theorem escape_ledger (v : List Ledger.Event) (o : Outcome) :
    Ledger.Walk escape .all (initial escape) v (.final o) ↔
      (v = ledger (straight true) ∧ o = .normal 123) ∨
      (v = ledger interrupted ∧ o = termination) := by
  simp [ledger_of_checks escape_check, escapeSet, ledger, or_and_right, exists_or, and_assoc]
  simp [eq_comm, and_comm]

theorem gap_ledger (v : List Ledger.Event) (o : Outcome) :
    Ledger.Walk gap .all (initial gap) v (.final o) ↔
      (v = ledger (straight false) ∧ o = .normal 123) ∨
      (v = ledger unrepaired ∧ o = diagnostic) := by
  simp [ledger_of_checks gap_check, gapSet, ledger, or_and_right, exists_or, and_assoc]
  simp [eq_comm, and_comm]

theorem retry_outcomes (o : Outcome) : OutcomeOf retry o ↔ o = .normal 123 ∨ o = .normal 1425 := by
  simp [outcomes_of_checks retry_check, retrySet, exists_or]

theorem ordered_outcomes (o : Outcome) : OutcomeOf ordered o ↔ o = .normal 123 := by
  simp [outcomes_of_checks ordered_check, orderedSet]

theorem escape_outcomes (o : Outcome) : OutcomeOf escape o ↔ o = .normal 123 ∨ o = termination := by
  simp [outcomes_of_checks escape_check, escapeSet, exists_or]

theorem gap_outcomes (o : Outcome) : OutcomeOf gap o ↔ o = .normal 123 ∨ o = diagnostic := by
  simp [outcomes_of_checks gap_check, gapSet, exists_or]

/-- On the same walk, x's generation-1 Marker has already stored 4
at adoption when the Gate constructor later throws 7. Neither observation
uses the destructor or the eventual value of the log. -/
def TagBeforeThrow (p : Program) (w : List Fact) (o : Outcome) : Prop :=
  ∃ s t u v left mid right i ty k vs m,
    Walk p (initial p) left s ∧ Step p .all s t ∧ InstalledAt s t x.marker 1 4 ∧
    Walk p t mid u ∧ Step p .all u v ∧ u = .live (.throwValue i ty :: k) (.num 7 :: vs) m ∧
    Walk p v right (.final o) ∧ w = left ++ (observe s t ++ (mid ++ (observe u v ++ right)))

theorem rollback_before_throw {rest : List Fact} {o : Outcome}
    (h : Walk p (initial p) (rollback ++ rest) (.final o)) :
    TagBeforeThrow p (rollback ++ rest) o := by
  let tail : List Fact :=
    [.life (.retired x.gate 1), .life (.automatic (x.markerTicket 1)), .marker x.marker 4] ++ rest
  obtain ⟨s, t, left, pre, st, tag4, suffix, word⟩ := h.cut_probe
    (pre := before ++ launch 1 false 4 3 ++ adopt (x.markerTicket 1))
    (f := .installed x.marker 1 4) (post := .raised 7 :: tail) rfl rfl
  obtain ⟨u, v, mid, between, uv, raised7, final, word'⟩ :=
    suffix.cut_probe (pre := []) (f := .raised 7) (post := tail) rfl rfl
  obtain ⟨i, ty, k, vs, m, throwing⟩ := probe_raised raised7
  exact ⟨s, t, u, v, left, mid, tail, i, ty, k, vs, m, pre, st, probe_installed tag4,
    between, uv, throwing, final, by rw [word, word']⟩

theorem retry_before_throw {w : List Fact}
    (h : Walk retry (initial retry) w (.final (.normal 1425))) :
    TagBeforeThrow retry w (.normal 1425) := by
  rcases (retry_exact w _).mp h with ⟨_, bad⟩ | ⟨rfl, _⟩
  · contradiction
  exact rollback_before_throw (rest := retire x 1 ++ launch 2 true 5 0 ++ success 2 5 true) h

theorem escape_before_throw {w : List Fact}
    (h : Walk escape (initial escape) w (.final termination)) :
    TagBeforeThrow escape w termination := by
  rcases (escape_exact w _).mp h with ⟨_, bad⟩ | ⟨rfl, _⟩
  · contradiction
  exact rollback_before_throw (rest := [.escaping 8 reason]) h

theorem gap_before_throw {w : List Fact}
    (h : Walk gap (initial gap) w (.final diagnostic)) :
    TagBeforeThrow gap w diagnostic := by
  rcases (gap_exact w _).mp h with ⟨_, bad⟩ | ⟨rfl, _⟩
  · contradiction
  exact rollback_before_throw (rest := retire x 1 ++ automatic y 0 2) h

/-- Two executions from the same initial state, distinct both in argument order
and in ledger events. Within each order the log binding can occur at any
of the three positions. -/
theorem retry_choices :
    Walk retry (initial retry) (straight true) (.final (.normal 123)) ∧
    Walk retry (initial retry) repaired (.final (.normal 1425)) ∧
    Fact.arguments true 3 4 ∈ straight true ∧ Fact.arguments false 4 3 ∈ repaired ∧
    ledger (straight true) ≠ ledger repaired := by
  refine ⟨(retry_exact ..).mpr (.inl ⟨rfl, rfl⟩), (retry_exact ..).mpr (.inr ⟨rfl, rfl⟩), ?_⟩
  decide +kernel

/-- In either case there is an actual conversion step from the corresponding
live field at the address taken before destruction. -/
theorem retry_pointer {w : List Fact} {o : Outcome} (h : Walk retry (initial retry) w (.final o)) :
    Fact.address tag ∈ w ∧
    ((o = .normal 123 ∧ Reads retry (initial retry) w (.final o) tag 1 3) ∨
     (o = .normal 1425 ∧ Reads retry (initial retry) w (.final o) tag 2 5)) := by
  rcases (retry_exact w o).mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨by decide +kernel, .inl ⟨rfl, h.reads (by decide +kernel)⟩⟩
  · exact ⟨by decide +kernel, .inr ⟨rfl, h.reads (by decide +kernel)⟩⟩


theorem ordered_pointer {w : List Fact} {o : Outcome}
    (h : Walk ordered (initial ordered) w (.final o)) :
    Fact.address tag ∈ w ∧ Reads ordered (initial ordered) w (.final o) tag 1 3 := by
  obtain ⟨rfl,rfl⟩ := (ordered_exact w o).mp h
  exact ⟨by decide +kernel, h.reads (by decide +kernel)⟩

theorem escape_pointer {w : List Fact}
    (h : Walk escape (initial escape) w (.final (.normal 123))) :
    Fact.address tag ∈ w ∧ Reads escape (initial escape) w (.final (.normal 123)) tag 1 3 := by
  rcases (escape_exact w _).mp h with ⟨rfl,_⟩ | ⟨_,bad⟩
  · exact ⟨by decide +kernel, h.reads (by decide +kernel)⟩
  · cases bad

def entries (v : List Ledger.Event) : List (Addr × Nat) :=
  v.filterMap fun
    | .automatic t => some (t.addr, t.generation)
    | .explicit a g => some (a, g)
    | _ => none

def visits (t : Tree) (g : Nat) : List (Addr × Nat) :=
  [(t.root,g), (t.branch,g), (t.gate,g), (t.marker,g)]

/-- A projection independent of both the log and the Marker value probes.
The only entry added by failed generation 1 is x.branch.marker. -/
theorem retry_entries {v : List Ledger.Event} {o : Outcome}
    (h : Ledger.Walk retry .all (initial retry) v (.final o)) :
    entries v = visits x 0 ++ visits y 0 ++ visits x 1 ∨
    entries v = visits x 0 ++ [(x.marker,1)] ++ visits y 0 ++ visits x 2 := by
  rcases (retry_ledger v o).mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · left
    decide +kernel
  · right
    decide +kernel

/-- The final step is the actual throw of 8. There is no later dispatch,
retirement of the throwing marker, reservation for repair or handler. -/
theorem escape_stop {w : List Fact}
    (h : Walk escape (initial escape) w (.final termination)) :
    w = rollback ++ [.escaping 8 reason] ∧
    entries (ledger w) = visits x 0 ++ [(x.marker,1)] ∧
    ∃ i ty k vs m, let r := State.live (.throwValue i ty :: k) (.num 8 :: vs) m
      Reaches escape .all (initial escape) r ∧ Step escape .all r (.final termination) := by
  rcases (escape_exact w _).mp h with ⟨_,bad⟩ | ⟨rfl,_⟩
  · cases bad
  · obtain ⟨i,ty,k,vs,m,pre,st,_⟩ := h.escaping (n := 8) (msg := reason) (by decide +kernel)
    exact ⟨rfl, by decide +kernel, i, ty, k, vs, m, pre, st⟩

end Theseus.Fixture
