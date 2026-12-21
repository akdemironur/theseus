import AuxiliaryTreeSweep
import TreeCaller

namespace Theseus.Tests.TreeCells
open Framework Framework.Tree TreeInput Logic

theorem linked : Header.Linked library program := by
  constructor <;> first | rfl | decide

theorem verified : VerifiedMain program (· = 3) (fun _ => False) :=
  TreeCaller.caller rfl (implement linked)

theorem sites :
    TreeBody.scan.statement = .loop active step .skip true ∧
    firstRead.info.atLoc = "tests/framework/tree/tree.hpp:15:22" ∧
    secondRead.info.atLoc = "tests/framework/tree/tree.hpp:17:22" := ⟨rfl,rfl,rfl⟩

theorem exampleTrace : Trail (Tree.initial TreeCaller.exampleTree) [4,5,8,9,6,7] :=
  .step .visit (.step .visit (.step .skip (.step .skip
    (.step .visit (.step .skip (.step .skip .done))))))

/-- The two leaf rows have equal values but different addresses.
Duplicating one of them preserves the number of reads. -/
theorem duplicate :
    ([4,5,8,9,8,9] : List Nat).length = 2 * TreeCaller.exampleTree.count ∧
    (entry TreeCaller.exampleTree)[6]? = (entry TreeCaller.exampleTree)[8]? ∧
    (entry TreeCaller.exampleTree)[7]? = (entry TreeCaller.exampleTree)[9]? ∧
    ¬ Trail (Tree.initial TreeCaller.exampleTree) [4,5,8,9,8,9] := by
  refine ⟨rfl,rfl,rfl,fun h => ?_⟩
  exact (by decide : ¬ ([4,5,8,9,8,9] : List Nat).Nodup) h.once.1

/-- Correct coverage alone cannot justify a reversal of the sibling order. -/
theorem swapped :
    ([4,5,6,7,8,9] : List Nat).Perm [4,5,8,9,6,7] ∧
    ¬ Trail (Tree.initial TreeCaller.exampleTree) [4,5,6,7,8,9] := by
  refine ⟨exampleTrace.exactly.symm,fun h => ?_⟩
  exact (by decide : ([4,5,6,7,8,9] : List Nat) ≠ [4,5,8,9,6,7])
    (h.order.trans exampleTrace.order.symm)

theorem nullCase : Trail (Tree.initial .empty) [] ∧ ¬ Trail (Tree.initial .empty) [1,2] := by
  refine ⟨.step .skip .done,fun h => ?_⟩
  have impossible : 1 < (entry .empty).length := ((h.once.2 1).mp List.mem_cons_self).2
  exact (Nat.lt_irrefl 1) impossible

theorem Reads.trail {p : Program} {c : Buffer.Input} {t : Shape} {n : Nat}
    {tasks : List Task} {indices : List Nat} (h : Reads p c t n tasks indices) :
    Trail tasks indices := by
  induction h with
  | done => exact .done
  | @step seen a rest next xs tail edge hit _ ih =>
    have eq : xs = pair a := by
      obtain ⟨shape,k⟩ := a
      cases shape with
      | empty => exact hit
      | fork l r => exact (show xs = [k,k+1] ∧ Both p c t seen l r k rest from hit).1
    rw [eq]
    exact .step edge ih

theorem rejectLoads (p : Program) (c : Buffer.Input) :
    ¬ Reads p c TreeCaller.exampleTree 0 (Tree.initial TreeCaller.exampleTree) [4,5,8,9,8,9] ∧
    ¬ Reads p c TreeCaller.exampleTree 0 (Tree.initial TreeCaller.exampleTree) [4,5,6,7,8,9] ∧
    ¬ Reads p c .empty 0 (Tree.initial .empty) [1,2] :=
  ⟨fun h => duplicate.2.2.2 h.trail, fun h => swapped.2 h.trail, fun h => nullCase.2 h.trail⟩

#print axioms Reads.trail
#print axioms rejectLoads
#print axioms verified
#print axioms exampleTrace
#print axioms duplicate
#print axioms swapped
#print axioms nullCase
end Theseus.Tests.TreeCells
