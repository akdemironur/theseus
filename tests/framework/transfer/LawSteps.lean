import LawInputs
import RecurrenceCases

/-! Replay the two selected recurrence updates with an explicit supply
of general integer laws. The physical and arithmetic premises remain
part of the caller obligations. -/
namespace ReviewedSteps
open Theseus Theseus.Tests Theseus.Logic Theseus.Framework.Recurrence
open RecurrenceCases RecurrenceSource

variable {u : Point} {k : Nat}

theorem strideBounds (h : series.pair.Closed zero k u) (bound : k < 25000) :
    series.pair.Safe u := by
  obtain ⟨hx,hy⟩ := seriesFormula h
  have cap : (k : Int)*k ≤ 25000*25000 := by
    exact InputMath.product (by omega) (by omega) (by omega) (by omega)
  have nonneg : 0 ≤ (k : Int)*k := InputMath.nonnegative (by omega) (by omega)
  rw [Int.mul_assoc] at hy
  change u.y = 3 * ((k : Int)*k) - 2 * k at hy
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · unfold Fits; omega
  · unfold Fits; omega
  · change Fits 2; unfold Fits; decide
  · change Fits (u.x + 2); unfold Fits; omega
  · change Fits 3 ∧ Fits 1 ∧ Fits (3*u.x) ∧ Fits (3*u.x+1)
    unfold Fits; omega
  · change Fits (u.y + (3*u.x+1)); unfold Fits; omega

theorem sumBounds (h : checksum.pair.Closed zero k u) (bound : k < 65535) :
    checksum.pair.Safe u := by
  obtain ⟨hx,hy⟩ := checksumFormula h
  have cap : (k : Int)*(k+1) ≤ 65534*65535 :=
    InputMath.product (by omega) (by omega) (by omega) (by omega)
  have nonneg : 0 ≤ (k : Int)*(k+1) := InputMath.nonnegative (by omega) (by omega)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · unfold Fits; omega
  · unfold Fits; omega
  · change Fits 1; unfold Fits; decide
  · change Fits (u.x + 1); unfold Fits; omega
  · trivial
  · change Fits (u.y + (1*(u.x+1)+0)); unfold Fits; omega

/-- Apply the actual selected pair in any memory satisfying its local
slot and lookup checks. The earlier four statements of the list body
still need the caller's link and ownership proofs. -/
theorem sumUpdate {h : Slots} {m : Memory} (inv : checksum.pair.Closed zero k u)
    (bound : k < 65535) (live : h.Live checksum.pair u m) :
    checksumSite.statement = checksum.loop ∧ ∃ out,
      h.Effect program checksum.pair checksum.pair.code u (checksum.pair.step u) m out ∧
      checksum.pair.Closed zero (k+1) (checksum.pair.step u) :=
  updated.apply inv live (sumBounds inv bound)

theorem strideUpdate {h : Slots} {m : Memory} (inv : series.pair.Closed zero k u)
    (bound : k < 25000) (live : h.Live series.pair u m) :
    seriesSite.statement = series.loop ∧ ∃ out,
      h.Effect program series.pair series.pair.code u (series.pair.step u) m out ∧
      series.pair.Closed zero (k+1) (series.pair.step u) :=
  old.apply inv live (strideBounds inv bound)

#print axioms strideBounds
#print axioms sumBounds
#print axioms strideUpdate
#print axioms sumUpdate
end ReviewedSteps
