import CompareAPrivate
import CompareCountdownSearch
import AccumulatorLink

/-! Run the same bounded encoding search on the original implementation. -/
namespace Accumulator.Baseline
open Theseus Framework Comparison Client Client.Native

theorem choice : search device = some (.up 0) ∧
    candidates.filter (fun c => test device c.apply) = [.up 0] := ⟨rfl,rfl⟩

theorem matched {p : Program} (link : Header.Linked Pair.a p) :
    Spec p advanceDef.key getDef.key concrete := by
  have hit : (search device).isSome := by rfl
  have proof := derive (selected link) hit
  have same : ((search device).get hit).apply = id := by
    funext n
    change 0 + n = n
    exact Int.zero_add n
  rw [same] at proof
  exact proof

theorem stepMatched : Complete Pair.clientStepA 4 7 :=
  clientStepA (matched stepA_checked.link) Single.stepLifetime (by decide)

theorem refuseMatched : Complete Pair.clientRefuseA 10 8 :=
  clientRefuseA (matched refuseA_checked.link) Single.refuseLifetime (by decide)

#print axioms choice
#print axioms matched
#print axioms stepMatched
#print axioms refuseMatched
end Accumulator.Baseline
