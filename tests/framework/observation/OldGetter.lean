import Observers

/-! Abstract the original observer proofs over the selected method and
    field. Every instantiation must establish the full table and layout
    checks for its own program. -/
namespace Observers.Store
open Theseus Theseus.Library

theorem carryA {p : Program} (d : Framework.Definition p) (f : Framework.Member p)
    (sel : Selected a d f) : GoalA p d.key := by
  intro m site n support _
  exact lift (valid := Accumulator.Ready m site n) (fun γ => support.read)
    (fun ready => sel.observe ready.direct rfl (loadA ready))
    (fun ready => ready.direct.runtime) (preserveA support)

theorem carryB {p : Program} (d : Framework.Definition p) (f : Framework.Member p)
    (sel : Selected b d f) : GoalB p d.key := by
  intro m s h support
  exact lift (valid := OwnerDestroy.Ready m s (Unique.targetOf h)) (fun γ => support.read)
    (fun ready => sel.observe (directB ready) rfl (loadB ready))
    (fun ready => ready.field.runtime) (preserveB support)

theorem originalA : GoalA Pair.a Accumulator.getDef.key :=
  carryA Accumulator.getDef Accumulator.valueDef ⟨rfl,rfl,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩

theorem originalB : GoalB Pair.b oldB.key :=
  carryB oldB OwnerDestroy.ptrB ⟨rfl,rfl,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩

#print axioms carryA
#print axioms carryB
#print axioms originalA
#print axioms originalB
end Observers.Store
