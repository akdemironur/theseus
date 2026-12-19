import Theseus.Library.Mini.Construct
import Theseus.Library.Mini.Create
import Theseus.Library.Mini.View
import Theseus.Library.Mini.PlanView

/-! Publish all five fresh ownership permissions and the four initialized
fields. The old heap is unchanged and the private receiver is retired. -/
noncomputable section
namespace Theseus.Library.Mini
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {m : Memory} {s : Site} {r : Plan} {f : Fresh} {γ : GName} {p : Program}

theorem Created.issue (created : Created f m) (post : Ready m f.site (State.empty r)) :
    heap γ f.before ⊢ |==> (heap γ m ∗ representation γ f.site (State.empty r)) := by
  refine Batch.issue (resources.unique post.layout) (fun _ _ mem => resources.valid post mem) ?_ ?_
  · intro k e ok mem
    obtain ⟨_,hb⟩ := ok.present
    have lt : k.1 < f.bs.size := (Array.getElem?_eq_some_iff.mp hb).choose
    have owned := resources.member mem
    simp only [State.owns,State.dynamic,State.empty,ne_eq,not_true_eq_false,false_and,
      inside,List.not_mem_nil,exists_false,or_self,or_false] at owned
    exact Nat.not_lt_of_ge owned.1 lt
  · intro k e ok
    obtain ⟨_,hb⟩ := ok.present
    exact ok.transport (created.other _ (Array.getElem?_eq_some_iff.mp hb).choose) created.runtime

theorem constructor (link : Header.Linked library p) : Constructor p concrete concretePlan := by
  intro γ f r i arg k vs type plan reference room
  change PlanLayout f.before r at plan
  have post := Fresh.ready plan
  have created := f.created (State.empty r) plan.direct.runtime
  refine Rule.lift (exit := .fall) (out := f.after (State.empty r))
    (Fresh.construct link type plan reference room k vs) ?_
  unfold Created.result
  simp only [concrete,concretePlan]
  iintro ⟨H,-⟩
  imod created.issue post $$ H with ⟨H,V⟩
  imodintro
  iframe
  ipureintro
  exact ⟨trivial,trivial,created,post.layout.plan,post.layout⟩

end Theseus.Library.Mini
