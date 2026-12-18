import Theseus.LocalEdit

namespace Theseus.Memory

/-- Local edits on disjoint storage can exchange order when both
    succeed in the original store. The final memories agree everywhere,
    including blocks outside both regions and the order of scope exits. -/
theorem LocalEdit.diamond {m u v : Memory}
    (left : LocalEdit s m first) (right : LocalEdit t m second)
    (apart : ∀ j, s j → ¬t j) (a : first m = .ok u) (b : second m = .ok v) :
    ∃ out, second u = .ok out ∧ first v = .ok out := by
  have frameA := left.frame a
  have frameB := right.frame b
  have unchangedB := frameA.restrict (t := t) (fun j ht hs => apart j hs ht)
  have unchangedA := frameB.restrict (t := s) apart
  obtain ⟨ab, runB, insideB, outsideB⟩ := right.success unchangedB b
  obtain ⟨ba, runA, insideA, outsideA⟩ := left.success unchangedA a
  have scope : ba.scopes = ab.scopes := insideA.scopes.trans outsideB.scopes.symm
  have blocks : ba.blocks = ab.blocks := by
    apply Array.ext_getElem?
    intro j
    by_cases hs : s j
    · exact (insideA.keep j hs).trans (outsideB.keep j (apart j hs)).symm
    by_cases ht : t j
    · exact (outsideA.keep j hs).trans (insideB.keep j ht).symm
    rw [outsideA.keep j hs, outsideB.keep j ht, frameB.keep j ht, frameA.keep j hs]
  have eq : ba = ab := by cases ba; cases ab; congr
  exact ⟨ab, runB, eq ▸ runA⟩

/-- If both paths independently fail, sequencing reports the first
    fault. This is the only obstruction to full executable equality. -/
theorem LocalEdit.exchange_iff {m : Memory}
    (left : LocalEdit s m first) (right : LocalEdit t m second)
    (apart : ∀ j, s j → ¬t j) :
    (first m >>= second) = (second m >>= first) ↔
      ∀ f g, first m = .error f → second m = .error g → f = g := by
  constructor
  · intro eq f g a b
    rw [a, b] at eq
    exact Except.error.inj eq
  · intro compatible
    cases a : first m with
    | error f =>
      cases b : second m with
      | error g => rw [compatible _ _ a b]; rfl
      | ok v => exact (left.failure ((right.frame b).restrict apart) a).symm
    | ok u =>
      cases b : second m with
      | error g => exact right.failure ((left.frame a).restrict (fun j ht hs => apart j hs ht)) b
      | ok v =>
        obtain ⟨_, ab, ba⟩ := left.diamond right apart a b
        exact ab.trans ba.symm

/-- Knowing only that the left-to-right execution succeeded already
    suffices to obtain a run in the opposite order with that result. -/
theorem LocalEdit.swap {m mid out : Memory}
    (left : LocalEdit s m first) (right : LocalEdit t m second)
    (apart : ∀ j, s j → ¬t j) (a : first m = .ok mid) (b : second mid = .ok out) :
    ∃ other, second m = .ok other ∧ first other = .ok out := by
  have exchange := (left.exchange_iff right apart).mpr (by simp [a])
  rw [a] at exchange
  cases initial : second m with
  | error f =>
    rw [initial] at exchange
    change second mid = .error f at exchange
    rw [b] at exchange
    contradiction
  | ok v =>
    rw [initial] at exchange
    exact ⟨v, rfl, exchange.symm.trans b⟩

end Theseus.Memory
