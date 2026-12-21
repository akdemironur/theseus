import CompositionExamples
import Theseus.RunTrace

/-! Project the common machine endpoint from the handler cut. The
    independent interpreter witnesses are absent here. -/
namespace Theseus.Framework.LifetimeComposition
open Logic RollbackTrace Failure Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {goal : Expect} {payload : Int} {expected : List Addr}

theorem Certified.segment (h : Certified p goal payload expected) :
    ∃ xs lost, Inventory p goal xs lost ∧
      Segment p (initial p) (.final (.normal goal.answer)) (word xs) := by
  obtain ⟨_,_,_,_,_,_,xs,lost,_,_,_,_,_,_,_,_,head,_,_,_,labels,_,_,_,caught,framed⟩ := h.cut
  have first := head.trans (framed 0 iprop(True)).path
  cases caught with
  | handled _ tail =>
    refine ⟨xs,lost,labels,?_⟩
    simpa using first.trans tail.finish

theorem Certified.allPrefixes (h : Certified p goal payload expected) :
    ∃ xs lost, Inventory p goal xs lost ∧
      ∀ {w s}, Walk p .all (initial p) w s →
        ∃ tail, word xs = w ++ tail ∧ Segment p s (.final (.normal goal.answer)) tail := by
  obtain ⟨xs,lost,labels,full⟩ := h.segment
  refine ⟨xs,lost,labels,?_⟩
  intro w s path
  rcases full.prefix path with done | ⟨_,tail,eq,rest⟩
  · exact done
  · cases rest with
    | refl => exact ⟨[],by simpa using eq.symm,.refl⟩
    | cons bad => cases bad

theorem Certified.sameWord (h : Certified p goal payload expected)
    {w v : List Event} {o r : Outcome}
    (a : Walk p .all (initial p) w (.final o))
    (b : Walk p .all (initial p) v (.final r)) : w = v ∧ o = r := by
  obtain ⟨_,_,_,path⟩ := h.segment
  obtain ⟨_,_,ha,ea⟩ := path.factor a
  obtain ⟨_,_,hb,eb⟩ := path.factor b
  cases ea
  case cons bad _ => cases bad
  cases eb
  case cons bad _ => cases bad
  exact ⟨ha.trans hb.symm,rfl⟩

theorem Certified.outcome (h : Certified p goal payload expected) (o : Outcome) :
    OutcomeOf p o ↔ o = .normal goal.answer := by
  obtain ⟨_,_,_,path⟩ := h.segment
  have actual := progress path
  constructor
  · rintro ⟨_,run,fin⟩
    cases fin
    obtain ⟨_,trace⟩ := reaches_iff.mp run
    exact (h.sameWord trace actual).2
  · rintro rfl
    exact ⟨_,actual.reaches,.done⟩

end Theseus.Framework.LifetimeComposition

namespace Composition
open Theseus Library.Recovery

theorem childResult (o : Outcome) : OutcomeOf child o ↔ o = .normal 42 :=
  failedChild.outcome o

theorem bodyResult (o : Outcome) : OutcomeOf body o ↔ o = .normal 24 :=
  failedBody.outcome o

#print axioms Framework.LifetimeComposition.Certified.segment
#print axioms Framework.LifetimeComposition.Certified.allPrefixes
#print axioms Framework.LifetimeComposition.Certified.sameWord
#print axioms childResult
#print axioms bodyResult
end Composition
