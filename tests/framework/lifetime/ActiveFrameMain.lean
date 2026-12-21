import ActiveFrame

namespace Composition.ActiveCut
open Theseus Logic Framework Framework.Failure Framework.LifetimeComposition
open RollbackTrace Library.Recovery Iris Iris.BI
local bi (IProp CppGF)

/-- The original prefix issues both integer tickets from the empty world.
    The invocation has no permission assumptions. The continuation receives
    the restored borrow and the unchanged live exception in the same world. -/
theorem handoff (γ : GName) (history : Word) (post : Post)
    (handler : world γ released ∗ point γ cell slot.generation 31 ∗
        point γ payload saved.generation 7 ⊢
      wp body resume (history ++ Failure.word [inner,outer]) post) :
    initialWorld γ (initial body) ⊢ wp body (initial body) history post := by
  have toCall : Segment body (initial body) inside.state
      [.adopted outer,.adopted inner,.entered inner] :=
    queued.trans entered
  apply toCall.wp
  change world γ {} ⊢ _
  refine (start_two liveBefore.1 liveBefore.2.1 liveBefore.2.2.1).trans
    ((bupd_mono ?_).trans wp_update)
  apply (compose γ (point γ payload saved.generation 7)).act.use
  rw [List.append_assoc]
  exact handler

theorem verified : VerifiedMain body (· = 24) (fun _ => False) := by
  intro γ
  apply handoff
  apply answer.wp
  apply wp_end
  unfold Logic.results
  iintro _
  ipureintro
  rfl

theorem results (o : Outcome) : OutcomeOf body o ↔ o = .normal 24 := by
  refine ⟨verified.only,?_⟩
  rintro rfl
  exact ⟨_,(progress entire).reaches,.done⟩

theorem histories (w : Word) (o : Outcome) :
    Walk body .all (initial body) w (.final o) ↔
    w = Failure.word [inner,outer] ∧ o = .normal 24 := by
  constructor
  · intro path
    obtain ⟨_,_,eq,tail⟩ := entire.factor path
    cases tail with
    | cons bad => cases bad
    | refl => exact ⟨eq,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact progress entire

end Composition.ActiveCut
