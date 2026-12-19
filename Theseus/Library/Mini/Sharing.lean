import Theseus.Library.Mini.Shared
import Theseus.Library.Mini.PlanView
import Theseus.Library.Mini.View

namespace Theseus.Library.Mini

theorem Layout.replan {s : Site} {q : State} {m out : Memory} {phase : Phase}
    (l : Layout m s q phase) (plan : PlanLayout out q.plan)
    (keep : ∀ j, q.owns s j → Kept m out j) : Layout out s q phase := by
  have rt := plan.direct.runtime
  refine ⟨l.vector.transport (fun j h => keep j (.inl h)) rt,
    plan,?_,l.zero,?_,l.legal,l.external,l.distinct⟩
  · intro x mem
    exact (l.items x mem).transport (fun j h => keep j (.inr (.inr ⟨x,mem,h⟩))) rt
  · intro nonempty
    obtain ⟨_,b,hb,plain⟩ := l.table nonempty
    exact ⟨rt,b,(keep _ (.inr (.inl ⟨nonempty,rfl⟩))
      (Array.getElem?_eq_some_iff.mp hb).choose).trans hb,plain⟩

theorem sharing : Shared concrete concretePlan where
  disjoint l := l.external
  restore l p keep := l.replan p (fun j own lt => keep j lt own)

end Theseus.Library.Mini
