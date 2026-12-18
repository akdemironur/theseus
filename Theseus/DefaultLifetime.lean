import Theseus.Semantics
import Theseus.Vacuous

namespace Theseus

/-- A scalar uses its single cell at index zero. A one-dimensional
    array uses its declared extent. -/
def defaultExtent : Ty → Nat
  | .array _ n => n
  | _ => 1

/-- For any successful default reservation, the next step completes all
    lifetimes with no initializer effects. The fresh object shadows prior
    names, preserves older blocks and can receive a first assignment at
    every valid index. No initialized value is inherited from storage. -/
theorem DefaultDeclaration.completes {m mid : Memory}
    (nonempty : 0 < m.blocks.size) (h : DefaultDeclaration i x k vs m s)
    (active : s = .live code stack mid) (p : Program) (mode : Policy) :
    ∃ a out, Step p mode s (.live k vs out) ∧
      Steps p mode 2 (.live (.exec (.uninit i x) :: k) vs m) (.live k vs out) ∧
      a = (⟨m.blocks.size, 0⟩ : Addr) ∧ out.lookup x.id = .ok (.loc a) ∧
      out.phaseAt a.block = some .live ∧ (∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]?) ∧
      ∀ j, j < defaultExtent x.ty →
        out.load (.loc ⟨a.block, j⟩) = .error (.ub "read of indeterminate value") ∧
        ∀ v, v ≠ .uninit → ∃ written,
          out.write (.loc ⟨a.block, j⟩) v = .ok written ∧
          written.load (.loc ⟨a.block, j⟩) = .ok v := by
  have start := Step.uninit (p := p) (mode := mode) h
  cases h with
  | @scalar _ a _ scalar reserve =>
    obtain ⟨fresh, _⟩ := Memory.reserveLocal_spec nonempty reserve .unit
    obtain ⟨out, init, named, live, _, read, _, old, write⟩ := Memory.vacuousLocal nonempty reserve
    have ordinary : ∀ name, x.ty ≠ .record name := by
      intro name eq
      rw [eq] at scalar
      contradiction
    have extent : defaultExtent x.ty = 1 := by
      cases ht : x.ty <;> first | rfl | (rw [ht] at scalar; contradiction)
    refine ⟨a, out, .initLocal (.scalar ordinary init),
      .cons start (.cons (.initLocal (.scalar ordinary init)) .refl),
      fresh, named, live, old, ?_⟩
    intro j hj
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (extent ▸ hj : j < 1))
    have here : (⟨a.block, j⟩ : Addr) = a := by rw [fresh, hj0]
    rw [here]
    refine ⟨read, fun v hv => ?_⟩
    obtain ⟨written, store, _, _, _, value, _⟩ := write v hv
    exact ⟨written, store, value⟩
  | @array t n _ a _ ht _ _ reserve =>
    obtain ⟨fresh, _⟩ := Memory.reserveLocalArray_spec reserve
    obtain ⟨_, before, _⟩ := Memory.reserveLocalArray_before nonempty reserve
    obtain ⟨out, fill, named, live, _, _, keep, cells⟩ :=
      Memory.reserveLocalArray_default nonempty reserve
    refine ⟨a, out, .defaultArray (.done fill),
      .cons start (.cons (.defaultArray (.done fill)) .refl),
      fresh, named, live, ?_, ?_⟩
    · intro j hj
      exact (keep j (by rw [fresh]; exact Nat.ne_of_lt hj)).trans (before j hj)
    · rw [ht, defaultExtent]
      intro j hj
      refine ⟨cells.read j hj, fun v hv => ?_⟩
      obtain ⟨written, store, value, _⟩ := cells.write j hj v hv
      exact ⟨written, store, value⟩
  | reference | invalid => contradiction
  | @scalarError f | @arrayError _ _ f => cases f <;> contradiction

end Theseus
