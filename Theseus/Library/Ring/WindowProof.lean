import Theseus.Library.Ring.WindowSave
import Theseus.Library.Ring.ClientReturn

/-! Universal result of the first hand caller. Nothing in this file
depends on the selected implementation or either imported program. -/
noncomputable section
namespace Theseus.Library.Ring.Client
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {V : View} {A : Attachment} {I : IteratorView} {L : IteratorLifetime I}
  {m : Memory} {γ : GName} {f : String} {n j : Nat} {x : Int} {xs : List Int}

namespace Window

theorem finish (api : Spec p V A) (recover : Recover V A)
    (saved : Saved n j m) (held : A.held (fresh n) m) (live : V.live (fresh n).site n m)
    (hist : Logic.Word) :
    heap γ m ∗ V.own (fresh n).site n γ xs ∗ owner γ 1 .auto .int n ∗ ownedInt γ j x ⊢
      wp p (.live (rest [last f]) [] m) hist (post x) := by
  have name : m.lookup "d18" = .ok (.loc ⟨j,0⟩) := by
    simp only [Memory.lookup,saved.listing]
    rfl
  have actions := localActions (ids := [j]) saved.listing held
    (by intro i h; simp at h; subst i; exact saved.first)
  have pending : Pending n (Dynamic.released m j) := by
    refine (saved.covers.retire saved.first).pending ⟨names j,[j],saved.listing,?_⟩
    intro i h
    simp at h
    subst i
    exact Dynamic.released_at saved.first.active.choose_spec.1
  obtain ⟨held',live'⟩ := saved.first.keepRing recover held live
  have endScope := destroy (γ := γ) (xs := xs) (hist := hist) (answer := x) api pending held' live'
  unfold rights at endScope
  unfold ownedInt
  iintro ⟨H,B,O,F,I⟩
  ihave %fact := Indexed.agreement $$ [$H $I]
  obtain ⟨b,slot⟩ := fact
  have path : To p (.live (rest [last f]) [] m) (.live destroyCode [.num x] (Dynamic.released m j)) :=
    (returnValue name slot (loc f 16 10)).trans ((localLeave actions x).trans saved.first.leave)
  iapply path.wp wp_update
  have drop := Scalar.release (γ := γ) (x := x) saved.first (V.range live).runtime
  unfold ownedInt at drop
  imod drop $$ [$H $F $I] with H
  imodintro
  iapply endScope $$ [$H $B $O]

theorem remaining (api : Spec p V A) (recover : Recover V A)
    (saved : Saved 3 j m) (held : A.held (fresh 3) m) (live : V.live (fresh 3).site 3 m)
    (room : m.blocks.size + 25 ≤ 2^31) (hist : Logic.Word) :
    heap γ m ∗ V.own (fresh 3).site 3 γ [30,40] ∗ owner γ 1 .auto .int 3 ∗ ownedInt γ j 20 ⊢
      wp p (.live (rest (afterStore f)) [] m) hist (post 20) := by
  refine (checkRest api.toOperations f).branch live saved.receiver (by omega) _ ?_
  intro mid events live' step
  have saved' := saved.after step
  have used := step.size
  refine (checkEmpty api.toOperations f).branch live' saved'.receiver (by omega) _ ?_
  intro out ev live'' change
  exact finish api recover (saved'.after change) (A.changed (A.changed held step) change) live'' _

theorem inspect (api : API p V A I L) (recover : Recover V A)
    (ctx : Context 3 m) (held : A.held (fresh 3) m) (live : V.live (fresh 3).site 3 m)
    (room : m.blocks.size + 78 ≤ 2^31) (hist : Logic.Word) :
    heap γ m ∗ rights V γ 3 [20,30,40] ⊢
      wp p (.live (rest (afterPush f)) [] m) hist (post 20) := by
  have full := checkCounts api.toOperations f 11 26 44 .full .used [20,30,40] rfl rfl
  refine full.branch live ctx.receiver (by omega) _ ?_
  intro mid events live' step
  have used := step.size
  have ctx' := ctx.after step
  refine (checkEnds api f).branch live' ctx'.receiver (by omega) _ ?_
  intro out ev live'' change
  have used' := change.size
  refine save api.toOperations recover (ctx'.after change) (A.changed (A.changed held step) change)
    live'' (by omega) f (afterStore f) _ _ ?_
  intro lastMemory h saved held''' live''' cost
  exact remaining api.toSpec recover saved held''' live''' (by omega) h

end Window

theorem verifyWindow (api : API p V A I L) (recover : Recover V A)
    (entry : Entry p f 3 (Window.tail f)) :
    VerifiedMain p (· = 20) (fun _ => False) := by
  apply start api.toSpec entry (by decide) (by decide)
  intro γ m ctx held live size
  have first := Window.checkCounts api.toOperations f 6 27 49 .empty .limit [] rfl rfl
  refine first.branch live ctx.receiver (by omega) _ ?_
  intro mid events live' step
  have used := step.size
  have bill : expense 3 [] [10,20,30,40] = 55 := rfl
  refine pushMany api.toOperations recover [10,20,30,40] [] 7 f (Window.afterPush f)
    (ctx.after step) (A.changed held step) live' ?_ (by omega) _ _ ?_
  · intro x mem
    simp at mem
    unfold Fits
    omega
  intro out ev ctx' held' live'' cost
  exact Window.inspect api recover ctx' held' live'' (by omega) ev

end Theseus.Library.Ring.Client
