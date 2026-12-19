import Theseus.Library.Ring.WeightedSetup
import Theseus.Library.Ring.WeightedFill

/-! Close the second independent client over the public contracts.
Its successive windows and products are consequences of the checked
loops. No path through an imported method is inspected here. -/
noncomputable section
namespace Theseus.Library.Ring.Client
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {V : View} {A : Attachment} {I : IteratorView} {L : IteratorLifetime I}
  {m : Memory} {n a b : Nat} {γ : GName} {f : String} {xs : List Int} {w z : Int}

namespace Weighted

theorem finish (api : Spec p V A) (recover : Recover V A)
    (locals : Locals n a b m) (held : A.held (fresh n) m) (live : V.live (fresh n).site n m)
    (hist : Logic.Word) :
    heap γ m ∗ V.own (fresh n).site n γ xs ∗ registers γ a b w z ∗ storage γ n a b ⊢
      wp p (.live (rest [finalRead f]) [] m) hist (post z) := by
  have actions := localActions (ids := [b,a]) locals.listing held (by
    intro i h
    simp at h
    rcases h with rfl|rfl
    · exact locals.result
    · exact locals.weight)
  let mid := Dynamic.released m b
  let last := Dynamic.released mid a
  have left := locals.weight.other locals.diff
  have pending : Pending n last := by
    refine ((locals.covers.retire locals.result).retire left).pending ⟨names a b,[b,a],locals.listing,?_⟩
    intro i h
    simp at h
    rcases h with rfl|rfl
    · exact (Dynamic.released_other _ (Ne.symm locals.diff)).trans
        (Dynamic.released_at locals.result.active.choose_spec.1)
    · exact Dynamic.released_at left.active.choose_spec.1
  obtain ⟨held',live'⟩ := locals.result.keepRing recover held live
  obtain ⟨held'',live''⟩ := left.keepRing recover held' live'
  have endScope := destroy (γ := γ) (xs := xs) (hist := hist) (answer := z) api pending held'' live''
  have dropResult := Scalar.release (γ := γ) (x := z) locals.result (V.range live).runtime
  have dropWeight := Scalar.release (γ := γ) (x := w) left (V.range live').runtime
  unfold rights at endScope
  unfold ownedInt at dropResult dropWeight
  unfold registers storage
  iintro ⟨H,B,⟨W,Z⟩,O,D,E⟩
  ihave %fact := Indexed.agreement $$ [$H $Z]
  obtain ⟨block,slot⟩ := fact
  have path : To p (.live (rest [finalRead f]) [] m) (.live destroyCode [.num z] last) :=
    (returnValue locals.resultName slot (loc f 13 10)).trans
      ((localLeave actions z).trans (locals.result.leave.trans left.leave))
  iapply path.wp wp_update
  imod dropResult $$ [$H $E $Z] with H
  imod dropWeight $$ [$H $D $W] with H
  imodintro
  iapply endScope $$ [$H $B $O]

theorem calculate (api : API p V A I L) (recover : Recover V A)
    (method : isMethod p unequalName = true) (ctx : Context 4 m)
    (held : A.held (fresh 4) m) (live : V.live (fresh 4).site 4 m)
    (room : m.blocks.size + 103 ≤ 2^31) (hist : Logic.Word) :
    heap γ m ∗ rights V γ 4 [3,4,5,6] ⊢
      wp p (.live (rest (setup f)) [] m) hist (post 50) := by
  refine declare f ctx held live (by omega) ?_
  intro a b mid locals held' live' size
  refine foldAll (k := rest [finalRead f]) api.toIterators recover method f (ordinary _)
    held' live' locals.ring locals.weightName locals.resultName sumWindow
    (by change mid.blocks.size + 101 ≤ _; omega) ?_
  intro out h change
  have current := A.changed held' change
  have active := recover current (change.range (V.range live')) (V.capacity live').1 (V.capacity live').2
  exact finish api.toSpec recover (locals.after change) current active h

end Weighted

theorem verifyWeighted (api : API p V A I L) (recover : Recover V A)
    (method : isMethod p unequalName = true) (entry : Entry p f 4 (Weighted.tail f)) :
    VerifiedMain p (· = 50) (fun _ => False) := by
  apply start api.toSpec entry (by decide) (by decide)
  intro γ m ctx held live size
  refine Weighted.fill api.toOperations recover f (Weighted.setup f) (fresh 4).events (post 50)
    ctx live held (by omega) ?_
  intro mid hist ctx' live' held' bill
  rw [Weighted.inserted]
  exact Weighted.calculate api recover method ctx' held' live' (by omega) hist

end Theseus.Library.Ring.Client
