import Theseus.Explore

namespace Theseus

/-! Evidence about the modeled outcomes of one program. A predicate
may describe a single result or a whole class of observations. Absence
is a negative conclusion only when every search limit was respected. -/

inductive Evidence where
  | reachable | excluded | inconclusive
  deriving Repr, DecidableEq, BEq

def Observed (p : Program) (q : Outcome → Bool) : Prop :=
  ∃ o, OutcomeOf p o ∧ q o = true

def Found (r : Exploration) (q : Outcome → Bool) : Prop :=
  ∃ o ∈ r.outcomes, q o = true

/-- A negative answer has a semantic premise. An inconclusive answer
only speaks about the finite list visited so far. -/
inductive EvidenceFor (p : Program) (r : Exploration) (q : Outcome → Bool) : Evidence → Prop where
  | reachable : Found r q → Observed p q → EvidenceFor p r q .reachable
  | excluded : r.complete = true → ¬ Observed p q → EvidenceFor p r q .excluded
  | inconclusive : r.complete = false → ¬ Found r q → EvidenceFor p r q .inconclusive

def evidence (r : Exploration) (q : Outcome → Bool) : Evidence :=
  if r.outcomes.any q then .reachable
  else if r.complete then .excluded else .inconclusive

def normalResult (n : Int) : Outcome → Bool
  | .normal k => k == n
  | _ => false

def undefinedBehavior : Outcome → Bool
  | .fault (.ub _) => true
  | _ => false

def unsupportedOutcome : Outcome → Bool
  | .fault (.unsupported _) => true
  | _ => false

def assertionFailure : Outcome → Bool
  | .fault (.assertion _) => true
  | _ => false

structure Assessment where
  normal : Evidence
  ub : Evidence
  unsupported : Evidence
  deriving Repr, DecidableEq

/-- These facts can coexist. For instance there may be a witness for
both the queried return value and a reachable undefined operation. -/
def assess (r : Exploration) (n : Int) : Assessment where
  normal := evidence r (normalResult n)
  ub := evidence r undefinedBehavior
  unsupported := evidence r unsupportedOutcome

theorem evidence_reachable_iff : evidence r q = .reachable ↔ Found r q := by
  unfold evidence Found
  rw [← List.any_eq_true]
  cases r.complete <;> cases r.outcomes.any q <;> decide

theorem evidence_inconclusive_iff :
    evidence r q = .inconclusive ↔ r.complete = false ∧ ¬ Found r q := by
  unfold evidence Found
  rw [← List.any_eq_true]
  split <;> simp_all

variable {p : Program} {nodes fuel arity : Nat} {q : Outcome → Bool}

theorem Found.sound (hit : Found (explore p nodes fuel arity) q) : Observed p q := by
  obtain ⟨o, mem, ok⟩ := hit
  exact ⟨o, explore_sound mem, ok⟩

theorem Observed.found (hc : (explore p nodes fuel arity).complete = true)
    (hit : Observed p q) : Found (explore p nodes fuel arity) q := by
  obtain ⟨o, path, ok⟩ := hit
  exact ⟨o, explore_complete hc path, ok⟩

theorem evidence_excluded_iff :
    evidence (explore p nodes fuel arity) q = .excluded ↔
      (explore p nodes fuel arity).complete = true ∧ ¬ Observed p q := by
  unfold evidence
  split
  · rename_i h
    have yes : Observed p q := Found.sound (List.any_eq_true.mp h)
    simp [yes]
  · rename_i h
    split
    · rename_i hc
      exact iff_of_true rfl ⟨hc, fun hit => h (List.any_eq_true.mpr (hit.found hc))⟩
    · simp_all

theorem evidence_iff :
    evidence (explore p nodes fuel arity) q = e ↔
      EvidenceFor p (explore p nodes fuel arity) q e := by
  cases e with
  | reachable =>
    rw [evidence_reachable_iff]
    exact ⟨fun h => .reachable h h.sound, fun h => by cases h; assumption⟩
  | excluded =>
    rw [evidence_excluded_iff]
    exact ⟨fun h => .excluded h.1 h.2, fun h => by cases h; constructor <;> assumption⟩
  | inconclusive =>
    rw [evidence_inconclusive_iff]
    exact ⟨fun h => .inconclusive h.1 h.2, fun h => by cases h; constructor <;> assumption⟩

theorem normal_observed_iff : Observed p (normalResult n) ↔ OutcomeOf p (.normal n) := by
  constructor
  · rintro ⟨o, path, hit⟩
    cases o <;> simp [normalResult] at hit
    exact hit ▸ path
  · exact fun h => ⟨_, h, by simp [normalResult]⟩

theorem assess_reachable (h : (assess (explore p nodes fuel arity) n).normal = .reachable) :
    OutcomeOf p (.normal n) :=
  normal_observed_iff.mp (Found.sound (evidence_reachable_iff.mp h))

theorem assess_excluded_iff :
    (assess (explore p nodes fuel arity) n).normal = .excluded ↔
      (explore p nodes fuel arity).complete = true ∧ ¬ OutcomeOf p (.normal n) := by
  simp only [assess, evidence_excluded_iff, normal_observed_iff]


theorem ub_observed_iff :
    Observed p undefinedBehavior ↔ ∃ reason, OutcomeOf p (.fault (.ub reason)) := by
  constructor
  · rintro ⟨(_ | (_ | _ | _) | _), path, hit⟩ <;> try contradiction
    exact ⟨_, path⟩
  · rintro ⟨reason, path⟩
    exact ⟨_, path, rfl⟩

theorem unsupported_observed_iff :
    Observed p unsupportedOutcome ↔ ∃ reason, OutcomeOf p (.fault (.unsupported reason)) := by
  constructor
  · rintro ⟨(_ | (_ | _ | _) | _), path, hit⟩ <;> try contradiction
    exact ⟨_, path⟩
  · rintro ⟨reason, path⟩
    exact ⟨_, path, rfl⟩

theorem assertion_observed_iff :
    Observed p assertionFailure ↔ ∃ reason, OutcomeOf p (.fault (.assertion reason)) := by
  constructor
  · rintro ⟨(_ | (_ | _ | _) | _), path, hit⟩ <;> try contradiction
    exact ⟨_, path⟩
  · rintro ⟨reason, path⟩
    exact ⟨_, path, rfl⟩

/-- A witness survives every change of limits that yields a complete
report. No ordering assumption on the two work lists is necessary. -/
theorem evidence_persists
    (hit : evidence (explore p nodes fuel arity) q = .reachable)
    (hc : (explore p n' f' a').complete = true) :
    evidence (explore p n' f' a') q = .reachable :=
  evidence_reachable_iff.mpr ((Found.sound (evidence_reachable_iff.mp hit)).found hc)

end Theseus
