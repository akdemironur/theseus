import RecurrenceSource
import Theseus.Framework.Recurrence
import Theseus.Framework.SelectionMode

/-! Source-bound applications. In a fresh external directory $out, run
the following command with and without --write and compile the resulting
module as RecurrenceSource. Put its object on LEAN_PATH for these tests.

```sh
.lake/build/bin/theseus import tests/framework/synthesis/Recurrence.hpp "$out/RecurrenceSource.lean" --name Theseus.Tests.RecurrenceSource.program --library --include examples/library --declarations --write
```
-/
namespace Theseus.Tests.RecurrenceCases
open Framework Framework.VC Framework.Recurrence Logic Logic.Indexed RecurrenceSource

def seriesDecl := cpp_select% (select program_declarations (.free "series")
  (some "int (int) noexcept") (some "_Z6seriesi"))
def checksumDecl := cpp_select% (select program_declarations (.free "reverse_checksum")
  (some "int (IntListNode *&) noexcept") (some "_Z16reverse_checksumRP11IntListNode"))

def seriesSite := cpp_select% (loopSite seriesDecl 2)
def checksumSite := cpp_select% (loopSite checksumDecl 3)
def series := cpp_select% (generate seriesSite.statement)
def checksum := cpp_select% (generate checksumSite.statement)

theorem old : Bound seriesSite ⟨``seriesDecl,[2]⟩ 8 series :=
  ⟨rfl,rfl,rfl,rfl,of_decide_eq_true rfl⟩
theorem updated : Bound checksumSite ⟨``checksumDecl,[3]⟩ 9 checksum :=
  ⟨rfl,rfl,rfl,rfl,of_decide_eq_true rfl⟩

#eval old.trace
#eval updated.trace

def seriesRead := old.atUpdate 0 series.pair.accumulate rfl
def seriesIncrement := old.atUpdate 1 series.pair.count rfl
def checksumIncrement := updated.atUpdate 0 checksum.pair.count rfl
def checksumRead := updated.atUpdate 1 checksum.pair.accumulate rfl

theorem picks :
    series.rank = .ok (.interval "d11") ∧ checksum.rank = .ok (.suffix "d14" "IntListNode") ∧
    series.earlier = [] ∧ checksum.earlier.length = 4 ∧
    series.pair.timing = .old ∧ checksum.pair.timing = .updated :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def zero : Point := ⟨0,0⟩

variable {u : Point} {k : Nat}

theorem seriesFormula (h : series.pair.Closed zero k u) :
    u.x = 2 * k ∧ u.y = 3 * (k : Int) * k - 2 * k := by
  have count : u.x = 0 + 2 * k := h.count
  have total : 2 * (u.y - 0) = 2 * (k : Int) * (3*0+1) +
      3 * 2 * k * ((k : Int)-1) := h.sum
  exact ⟨by omega,by grind⟩

theorem checksumFormula (h : checksum.pair.Closed zero k u) :
    u.x = k ∧ 2*u.y = (k : Int)*(k+1) := by
  have count : u.x = 0 + 1 * k := h.count
  have total : 2 * (u.y - 0) = 2 * (k : Int) * (1*0+1) +
      1 * 1 * k * ((k : Int)-1) := h.sum
  exact ⟨by omega,by grind⟩

theorem seriesSafe (h : series.pair.Closed zero k u) (bound : k < 25000) :
    series.pair.Safe u := by
  obtain ⟨hx,hy⟩ := seriesFormula h
  have cap : (k : Int)*k ≤ 25000*25000 := by
    exact Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have nonneg : 0 ≤ (k : Int)*k := Int.mul_nonneg (by omega) (by omega)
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

theorem checksumSafe (h : checksum.pair.Closed zero k u) (bound : k < 65535) :
    checksum.pair.Safe u := by
  obtain ⟨hx,hy⟩ := checksumFormula h
  have cap : (k : Int)*(k+1) ≤ 65534*65535 :=
    Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have nonneg : 0 ≤ (k : Int)*(k+1) := Int.mul_nonneg (by omega) (by omega)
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
theorem checksumStep {h : Slots} {m : Memory} (inv : checksum.pair.Closed zero k u)
    (bound : k < 65535) (live : h.Live checksum.pair u m) :
    checksumSite.statement = checksum.loop ∧ ∃ out,
      h.Effect program checksum.pair checksum.pair.code u (checksum.pair.step u) m out ∧
      checksum.pair.Closed zero (k+1) (checksum.pair.step u) :=
  updated.apply inv live (checksumSafe inv bound)

theorem seriesStep {h : Slots} {m : Memory} (inv : series.pair.Closed zero k u)
    (bound : k < 25000) (live : h.Live series.pair u m) :
    seriesSite.statement = series.loop ∧ ∃ out,
      h.Effect program series.pair series.pair.code u (series.pair.step u) m out ∧
      series.pair.Closed zero (k+1) (series.pair.step u) :=
  old.apply inv live (seriesSafe inv bound)

end Theseus.Tests.RecurrenceCases
