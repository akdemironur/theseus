import Theseus.CoreSafety
import Theseus.FixtureAdmissions
import Theseus.FixtureResults

/-! Apply the uniform theorem to the very same Program and Step paths
used for the detailed observational equivalences. -/

namespace Theseus.Fixture

variable {p : Program} {w v : List Fact} {s t u : State}

theorem Walk.trans (left : Walk p s w t) (right : Walk p t v u) : Walk p s (w ++ v) u := by
  induction left with
  | refl => exact right
  | cons h _ ih => rw [List.append_assoc]; exact .cons h (ih right)

/-- Safety at the given cut and all its immediate successors. The separate
extension uses termination, retaining all additional probes of the prefix. -/
structure Verified (p : Program) (predictions : List Result) : Prop where
  accepted : CoreLife.Accepted p
  safe : ∀ {w s}, Ledger.Walk p .all (initial p) w s → CoreLife.SafeCut p w s
  noFault : ∀ f, ¬ Reaches p .all (initial p) (.final (.fault f))
  terminates : Acc (fun t s => Step p .all s t) (initial p)
  extend : ∀ {w s}, Walk p (initial p) w s →
    CoreLife.SafeCut p (ledger w) s ∧
    ∃ v o, Walk p s v (.final o) ∧ CoreLife.Permitted o ∧ (w ++ v, o) ∈ predictions

theorem verified {expected : List Result}
    (a : CoreLife.Accepted p)
    (exactSet : ∀ w o, Walk p (initial p) w (.final o) ↔ (w, o) ∈ expected) :
    Verified p expected := by
  obtain ⟨_, safe, noFault, terminates, _⟩ := CoreLife.lifetime_safety a
  refine ⟨a, safe, noFault, terminates, ?_⟩
  intro w s path
  obtain ⟨_, o, suffix, allowed⟩ := a.extend path.erase
  obtain ⟨v, rest, _⟩ := of_ledger suffix
  exact ⟨safe path.erase, v, o, rest, allowed, (exactSet _ _).mp (path.trans rest)⟩

theorem retry_verified : Verified retry retrySet :=
  verified retry_accepted (exact_of_checks retry_check)

theorem ordered_verified : Verified ordered orderedSet :=
  verified ordered_accepted (exact_of_checks ordered_check)

theorem escape_verified : Verified escape escapeSet :=
  verified escape_accepted (exact_of_checks escape_check)

/-- Genuine alternatives after acceptance. The distinct words here already
differ after forgetting the argument probes and the logged digits. -/
theorem admitted_choices :
    CoreLife.Accepted retry ∧
    ∃ v w, v ≠ w ∧
      Ledger.Walk retry .all (initial retry) v (.final (.normal 123)) ∧
      Ledger.Walk retry .all (initial retry) w (.final (.normal 1425)) ∧
      CoreLife.SafeCut retry v (.final (.normal 123)) ∧
      CoreLife.SafeCut retry w (.final (.normal 1425)) := by
  obtain ⟨a, b, _, _, distinct⟩ := retry_choices
  exact ⟨retry_accepted, _, _, distinct, a.erase, b.erase,
    retry_verified.safe a.erase, retry_verified.safe b.erase⟩

/-- Distinct outcomes force an actual fork with a common prefix, even if
there are choices elsewhere which would rejoin without changing the result. -/
theorem fork_of_outcomes {a b : Outcome} {v w : List Ledger.Event}
    (left : Ledger.Walk p .all s v (.final a))
    (right : Ledger.Walk p .all s w (.final b)) (ne : a ≠ b) :
    ∃ r t u common vl wr, Ledger.Walk p .all s common r ∧ t ≠ u ∧
      Step p .all r t ∧ Step p .all r u ∧
      Ledger.Walk p .all t vl (.final a) ∧ Ledger.Walk p .all u wr (.final b) ∧
      v = common ++ (Ledger.observe r t ++ vl) ∧
      w = common ++ (Ledger.observe r u ++ wr) := by
  generalize far : State.final a = endA at left
  induction left generalizing w with
  | refl =>
    cases far
    cases right with
    | refl => contradiction
    | cons st _ => cases st
  | @cons start t rest dest l tail ih =>
    cases right with
    | refl => cases l
    | @cons _ u suff _ r later =>
      by_cases eq : t = u
      · subst u
        obtain ⟨z, one, two, common, vl, wr, pre, neq, st₁, st₂, aPath, bPath, lv, rv⟩ :=
          ih later far
        exact ⟨_, _, _, _, _, _, .cons l pre, neq, st₁, st₂, aPath, bPath,
          by rw [lv, List.append_assoc], by rw [rv, List.append_assoc]⟩
      · subst dest
        exact ⟨_, _, _, _, _, _, .refl, eq, l, r, tail, later, rfl, rfl⟩

theorem retry_fork :
    ∃ r t u common vl wr,
      Ledger.Walk retry .all (initial retry) common r ∧ CoreLife.SafeCut retry common r ∧
      t ≠ u ∧ Step retry .all r t ∧ Step retry .all r u ∧
      Ledger.Walk retry .all t vl (.final (.normal 123)) ∧
      Ledger.Walk retry .all u wr (.final (.normal 1425)) ∧
      ledger (straight true) = common ++ (Ledger.observe r t ++ vl) ∧
      ledger repaired = common ++ (Ledger.observe r u ++ wr) := by
  obtain ⟨left, right, _⟩ := retry_choices
  obtain ⟨r, t, u, common, vl, wr, pre, rest⟩ :=
    fork_of_outcomes left.erase right.erase (by decide)
  exact ⟨r, t, u, common, vl, wr, pre, retry_verified.safe pre, rest⟩

/-- The UB witness alone suffices to refute admission. This proof is
independent of gap_rejected, which uses only the syntactic screen. -/
theorem gap_unsafe :
    OutcomeOf gap diagnostic ∧ ¬ CoreLife.Accepted gap := by
  have ub := (gap_outcomes diagnostic).mpr (.inr rfl)
  refine ⟨ub, ?_⟩
  intro accepted
  obtain ⟨_, reached, final⟩ := ub
  cases final
  exact accepted.no_fault _ reached

end Theseus.Fixture
