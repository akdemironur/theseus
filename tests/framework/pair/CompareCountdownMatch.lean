import CompareCountdownSearch
import CompareCountdownPrivate

/-! The only provider input to the search is the private model. The
    original expected view is checked by definitional equality at use. -/
namespace Accumulator.Comparison
open Theseus Framework

theorem matched {p : Program} (link : Header.Linked Pair.equalA p) :
    Spec p Equal.advance.key Equal.get.key Equal.view :=
  derive (selected link) (by rfl)

theorem choice : search device = some (.down 10) ∧
    candidates.length = 22 ∧ test device (.up 0 : Coding).apply = false :=
  ⟨rfl,rfl,rfl⟩

#print axioms matched
#print axioms choice
end Accumulator.Comparison
