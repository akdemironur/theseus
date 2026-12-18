import Theseus.ScalarExecution

namespace Theseus.Scalar

private theorem Segment.first (h : Segment p c k s u) (ne : s ≠ u) :
    ∃ t, Step p .all s t ∧ Segment p c k t u := by
  cases h with
  | refl => contradiction
  | step h rest => exact ⟨_, h, rest⟩

/-- The caller reads using the memory at this reduction, even when
another function has changed it since the glvalue was produced. -/
theorem Performs.load_iff :
    Performs p k vs m (.apply (.cast i "LValueToRValue") loc) c (.ok v) m' ↔
      m.load loc = .ok v ∧ m' = m := by
  have shape : applyCast i "LValueToRValue" (.resumeScalar c :: k) (loc :: vs) m =
      checked i ((m.load loc).map fun value =>
        State.live (.resumeScalar c :: k) (value :: vs) m) := by
    cases read : m.load loc <;>
      simp [applyCast, castValue, pop, read, Bind.bind, Except.bind, Except.map] <;> rfl
  constructor
  · intro performed
    cases performed with
    | returned seg =>
      obtain ⟨s, hs, rest⟩ := seg.first (by simp [launch])
      cases hs
      rw [shape] at rest
      cases read : m.load loc with
      | error err =>
        cases err <;> simp [read, Except.map, checked, invalid] at rest <;> cases rest
      | ok w =>
        simp [read, Except.map, checked] at rest
        have eq := rest.at_return
        simp only [State.live.injEq, List.cons.injEq] at eq
        exact ⟨congrArg Except.ok eq.2.1.1.symm, eq.2.2⟩
  · rintro ⟨read, rfl⟩
    apply Performs.returned
    refine Segment.step (prefixCode := []) .convert ?_
    rw [List.nil_append, shape, read]
    exact .refl

/-- Numerical operands cannot take the unrelated-pointer equality rule.
A primitive fault therefore has a unique next state, regardless of the
suspended context, the rest of the caller, or the search policy. -/
theorem numerical_fault_iff
    (err : binaryOp m i.ty op (.num x) (.num y) = .error (.ub msg)) :
    Step p mode (launch k vs m (.combine (.free i op) (.num x) (.num y),c)) out ↔
      out = .final (.fault (.ub s!"{i.atLoc}: {msg}")) := by
  constructor
  · intro h
    cases h with
    | applyBinary h =>
      cases h with
      | ok pair success =>
        cases pair
        rw [err] at success
        contradiction
      | error pair failure =>
        cases pair
        rw [err] at failure
        cases failure
        rfl
  · rintro rfl
    exact .applyBinary (.error (f := .ub msg) rfl err)

theorem Performs.numerical_fault
    (err : binaryOp m i.ty op (.num x) (.num y) = .error (.ub msg)) :
    Performs p k vs m (.combine (.free i op) (.num x) (.num y)) c
      (.error (.final (.fault (.ub s!"{i.atLoc}: {msg}")))) m :=
  .final (.step (prefixCode := []) (.applyBinary (.error rfl err)) .refl)

/-- End of the region and end of the program are different boundaries.
A normal result is pushed once. It cannot be recomputed or overwritten. -/
theorem finish_iff :
    Step p .all (.live (.resumeScalar .top :: k) (v :: vs) m) out ↔
      out = .live k (v :: vs) m := by
  rw [resume_step_iff]
  constructor
  · rintro (⟨_, he, eq⟩ | ⟨_, _, ready, _⟩)
    · cases he
      exact eq
    · cases ready
  · exact fun h => .inl ⟨_, rfl, h⟩

end Theseus.Scalar
