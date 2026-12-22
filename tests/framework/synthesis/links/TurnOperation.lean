import TemplateReverse
import ChainCompareCaller

/-! Common method cut. The numeric/rank proof, physical frame and
ownership equation have independent parameters and one endpoint. -/
noncomputable section
namespace Theseus.Tests.InferTurn
open Framework Logic Logic.Indexed Library Library.IntList ChainView Templates
open Iris Iris.BI
local bi (IProp CppGF)

def FrameLaw := ∀ {m : Memory} {s : Site} {xs : List Node},
  Ready m s xs → Effect m (reversed m s xs) s xs .reverse

theorem manualFrame : FrameLaw := by
  intro m s xs h
  exact h.reverse_effect

theorem realize (frame : FrameLaw) (tickets : ChainCompare.Law)
    (arm : Facts .reverse) : Reverse.Goal := by
  intro p link γ m s xs k vs ordinary live _ room i order args given
  have extract : heap γ m ∗ (concrete.own γ s xs ∗ Action.reverse.input γ) ⊢ ⌜Ready m s xs⌝ := by
    dsimp only [concrete]
    iintro ⟨W,C,-⟩
    iapply representation.ready live.1 $$ [$W $C]
  apply Rule.inspect extract
  intro h
  change m.blocks.size + (xs.length + 2) ≤ 2^31 at room
  apply Rule.lift (exit := .value .unit) (out := reversed m s xs)
    (Reverse.stable arm link h live.2.1 given (ordinary m _) (by omega)).to
  have transaction := ChainCompare.update (γ := γ) tickets h
  have edits := frame h
  rw [own_eq] at transaction
  dsimp only [post,concrete,Action.result,Action.next,Action.input,Action.output]
  iintro ⟨W,R,X⟩
  imod transaction $$ [$W $R] with ⟨W,R⟩
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,h.reverse.live (edits.dead 0 live.2.1),edits⟩

end Theseus.Tests.InferTurn
