import Theseus.Applications.AbortChild
import Theseus.Applications.AbortBody
import Theseus.Applications.AbortWitness

namespace Theseus.Applications.Recovery
open Library.Recovery Framework.Failure Logic RollbackTrace

def Exactly (p : Program) (goal : Expect) : Prop :=
  (∀ o, OutcomeOf p o ↔ o = .normal goal.answer) ∧
  ∃ xs lost,
    Walk p .all (initial p) (word xs) (.final (.normal goal.answer)) ∧
    Inventory p goal xs lost ∧ Cuts p (initial p) lost ∧
    Checkpoint p (initial p) goal xs ∧ ∀ t ∈ lost, Event.entered t ∉ word xs

theorem exactOf {p : Program} {goal : Expect}
    (proof : Verified p goal) (witness : OutcomeOf p (.normal goal.answer)) :
    Exactly p goal := by
  refine ⟨fun _ => ⟨proof.main.only,fun eq => eq.symm ▸ witness⟩,?_⟩
  obtain ⟨_,path,done⟩ := witness
  cases done
  obtain ⟨_,walk⟩ := observed path
  obtain ⟨xs,lost,order,cuts,check,rfl,_,excluded⟩ := proof.observed walk
  exact ⟨xs,lost,walk,order,cuts,check,excluded⟩

theorem childExact : Exactly child ⟨["Reset"],["Refuse","Batch"],40,42⟩ :=
  exactOf childFailure childReached

theorem bodyExact : Exactly body ⟨["Inner","Outer"],["NestedPair"],31,24⟩ :=
  exactOf bodyFailure bodyReached

end Theseus.Applications.Recovery
