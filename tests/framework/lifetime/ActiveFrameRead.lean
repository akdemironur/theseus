import ActiveFrameMain

namespace Composition.ActiveCut
open Theseus Logic Framework Framework.Failure Framework.LifetimeComposition
open RollbackTrace Library.Recovery Iris Iris.BI
local bi (IProp CppGF)

/-- The two points agree with the same live machine store. In particular
    preserving the exception does not by itself restore the borrowed cell. -/
theorem readBoth (γ : GName) (x y : Int) :
    world γ released ∗ point γ cell slot.generation x ∗ point γ payload saved.generation y ⊢
      ⌜released.load (.loc cell) = .ok (.num x) ∧ released.load q.ex.loc = .ok (.num y)⌝ := by
  iintro ⟨W,A,B⟩
  ihave %ha := agreement γ released cell slot.generation x $$ [$W $A]
  ihave %hb := agreement γ released payload saved.generation y $$ [$W $B]
  ipureintro
  obtain ⟨_,left,_⟩ := ha
  obtain ⟨_,right,_⟩ := hb
  rw [liveBefore.2.2.2]
  exact ⟨left.load,right.load⟩

theorem stale (γ : GName) :
    world γ released ∗ point γ cell slot.generation 8 ∗ point γ payload saved.generation 7 ⊢
      False := by
  iintro H
  ihave %bad := readBoth γ 8 7 $$ H
  ipureintro
  have wrong := liveAfter.1.load.symm.trans bad.1
  cases wrong

theorem noLostException {out : Memory} (lost : out.blocks[payload.block]? = some none) :
    ¬ Retained caller effect out := by
  intro preserved
  have still := (preserved.slots _ (show caller.protects payload.block from rfl)).trans
    (liveAfter.2.2.2.symm.trans liveAfter.2.2.1.present)
  rw [lost] at still
  cases still

def observed (history : Word) : Post := fun w o =>
  iprop(⌜w = history ++ Failure.word [inner,outer] ∧ o = .normal 24 ∧
    released.load (.loc cell) = .ok (.num 31) ∧ released.load q.ex.loc = .ok (.num 7)⌝)

/-- Read the values at propagation. The postcondition describes this live
    point even though the handler later reclaims both allocations. -/
theorem checked (γ : GName) (history : Word) :
    initialWorld γ (initial body) ⊢ wp body (initial body) history (observed history) := by
  apply handoff
  apply answer.wp
  apply wp_end
  unfold observed
  iintro H
  ihave %both := readBoth γ 31 7 $$ H
  ipureintro
  exact ⟨rfl,rfl,both⟩

end Composition.ActiveCut
