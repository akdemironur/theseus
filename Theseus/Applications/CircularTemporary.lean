import Theseus.Applications.CircularRead
import Theseus.Library.Ring.Rvalue

/-! Materialize and retire an rvalue operand around a possibly
    overwriting call. The receiver is available on either side of
    materialization. -/
noncomputable section
namespace Theseus.Applications.Circular
open Logic Logic.Indexed Iris Iris.BI Framework Framework.Borrowed Framework.Dialogue Library Library.Ring
local bi (IProp CppGF)

export Library.Ring.Client (literalCall literalPush)
alias outside := Library.Ring.Client.outside
alias callLiteral := Library.Ring.Client.callLiteral
alias pushLiteral := Library.Ring.Client.pushLiteral

variable {p : Program} {V : View} {A : Attachment} {n : Nat} {x : Int}

theorem materialize {u o l q : String} (api : Operations p V) (recover : Recover V A)
    {xs : List Int} (fit : Fits x) :
    Do p (focus V A u o n) xs (literalPush l q o x)
      (Model.window n xs x) (1+pushCost n xs) := by
  intro γ m k vs ready phase room hist Φ R next
  change Ready V A u o n m at ready
  dsimp only [focus] at next ⊢
  refine pushLiteral api recover ready.held ready.live ready.name phase xs fit
    (by omega) l q hist Φ R ?_
  intro e out ev
  iintro ⟨H,⟨%facts,Q⟩,R⟩
  obtain ⟨rfl,rfl,live,_,step⟩ := facts
  dsimp only [resume]
  iapply next out _ (ready.after live step) (step.widen (fun _ _ => trivial)) $$ [$H $Q $R]

end Theseus.Applications.Circular
