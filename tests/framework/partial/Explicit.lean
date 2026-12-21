import tests.framework.partial.Separate

/-! Construct each traversal with both handwritten derivations.
    Keep the public operation adapters and ordinary caller unchanged. -/
noncomputable section
namespace Theseus.Tests.Explicit
open Framework Framework.VC Framework.JointLoop Framework.SeparateLoop
open Logic Logic.Indexed Library Iris
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {p : Program}

theorem scan : Separate.Scan.Target p := by
  apply Separate.Scan.realize
  intro w m F γ ops P link
  exact combine (JointSearch.laws ops P link) (Separate.Scan.byHandCost ops P)
    (Separate.Scan.byHandOwn ops P)

theorem clear (link : Header.Linked IntList.library p) : Applications.Nodes.Offers p .clear := by
  apply Separate.Drain.realize link
  intro γ m s xs
  exact combine (JointDrain.laws link (.inl rfl)) Separate.Drain.byHandCost Separate.Drain.byHandOwn

theorem untilKey : Separate.Partial.Target := by
  apply Separate.Partial.realize
  intro γ m s xs a key
  exact combine JointPartial.laws Separate.Partial.byHandCost Separate.Partial.byHandOwn

section
open JointPartial.Witness

theorem partialCase (γ : GName) : Whole γ (populated 7) input 7 6 [z] :=
  Separate.Cases.whole (filled 7) γ
    (combine JointPartial.laws Separate.Partial.byHandCost Separate.Partial.byHandOwn)

theorem completeCase (γ : GName) : Whole γ (populated 9) input 9 8 [] :=
  Separate.Cases.whole (filled 9) γ
    (combine JointPartial.laws Separate.Partial.byHandCost Separate.Partial.byHandOwn)

theorem emptyCase (γ : GName) : Whole γ vacant [] 7 2 [] :=
  Separate.Cases.whole empty γ
    (combine JointPartial.laws Separate.Partial.byHandCost Separate.Partial.byHandOwn)

theorem three (γ : GName) :
    Whole γ (populated 7) input 7 6 [z] ∧ Whole γ (populated 9) input 9 8 [] ∧
      Whole γ vacant [] 7 2 [] :=
  ⟨partialCase γ,completeCase γ,emptyCase γ⟩

end

#print axioms scan
#print axioms clear
#print axioms untilKey
#print axioms partialCase
#print axioms completeCase
#print axioms emptyCase
#print axioms three

open Lean

-- Require both providers in each individual root. The aggregate witness
-- cannot supply a missing dependency to one of its component proofs.
set_option maxHeartbeats 8000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  if env.header.moduleNames.contains `tests.framework.partial.Manual then
    throwError "unexpected manual route import"
  let families := [`Theseus.Tests.Separate.Scan, `Theseus.Tests.Separate.Drain,
                   `Theseus.Tests.Separate.Partial]
  let completed := families.flatMap fun family =>
    [family ++ `joint, family ++ `independent, family ++ `handCost, family ++ `handOwnership]
  let blocked := completed ++ [`Theseus.Tests.Manual,`Theseus.Framework.Physical,
    ``Plan.run,``inferCosts,``inferResources,``localFacts,``budget,``SeparateLoop.separate,
    ``Model.Laws.rule,``Model.Laws.atTest,``Model.Laws.advance,``Model.Laws.stop,``Model.Prefix.advance,
    ``Model.chargeMove,``Model.chargeStop,``JointSearch.invoke,``JointDrain.clear,``JointDrain.traversal,
    ``JointPartial.drainUntil,``Separate.Cases.three,``Separate.Cases.withoutCost,
    ``Separate.Cases.withoutOwnership,``Separate.Cases.finalTest,``JointPartial.Witness.Initial.whole,
    ``JointPartial.Witness.Initial.invoke,``JointPartial.Witness.partialRun,
    ``JointPartial.Witness.completeRun,``JointPartial.Witness.emptyRun]
  let used := [``combine,``Costs.execute,``Resources.history,``Model.Laws.cleanup]
  let operations := [``scan,``clear,``untilKey]
  let laws := [``JointSearch.laws,``JointDrain.laws,``JointPartial.laws]
  for i in [:3] do
    let family := families[i]!
    checkPass env [operations[i]!] (blocked ++ operations.erase operations[i]! ++
      [`Theseus.Tests.JointPartial.Witness,`Theseus.Tests.Separate.Cases])
      (used ++ [laws[i]!, family ++ `byHandCost, family ++ `byHandOwn, family ++ `realize, ``Run.rule])
  let witnesses := [``partialCase,``completeCase,``emptyCase]
  let needed := used ++ [``Separate.Cases.whole,``Separate.Partial.byHandCost,
    ``Separate.Partial.byHandOwn,``JointPartial.laws,``JointPartial.endpoint,``JointPartial.leave]
  for root in witnesses do
    checkPass env [root] (blocked ++ operations ++ witnesses.erase root) needed
  checkPass env [``three] (blocked ++ operations) (needed ++ witnesses)

end Theseus.Tests.Explicit
