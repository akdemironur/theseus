import CompareAPrivate
import AccumulatorLink

/-! Explicit identity representation, installed at both native callers. -/
namespace Accumulator.Baseline
open Theseus Framework Comparison Client Client.Native

theorem record : Laws device id where
  exactCost := rfl
  input _ h := decide_eq_true (p := 0 ≤ _ ∧ _ ≤ 10) h
  advance _ _ := rfl
  total _ _ := List.cons_ne_nil _ _
  output _ _ _ h := List.mem_singleton.mp h
  observer _ _ := rfl
  footprint _ _ h := of_decide_eq_true h

theorem manual {p : Program} (link : Header.Linked Pair.a p) :
    Spec p advanceDef.key getDef.key concrete :=
  install (selected link) record

theorem stepManual : Complete Pair.clientStepA 4 7 :=
  clientStepA (manual stepA_checked.link) Single.stepLifetime (by decide)

theorem refuseManual : Complete Pair.clientRefuseA 10 8 :=
  clientRefuseA (manual refuseA_checked.link) Single.refuseLifetime (by decide)

#print axioms record
#print axioms manual
#print axioms stepManual
#print axioms refuseManual
end Accumulator.Baseline
