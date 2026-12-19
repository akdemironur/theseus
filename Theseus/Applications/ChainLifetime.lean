import Theseus.Applications.ChainBirth
import Theseus.Applications.ChainEnd

noncomputable section
namespace Theseus.Applications.Nodes
open Library Library.IntList Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

theorem construct {p : Program} (linked : Header.Linked library p) : Construct p concrete := by
  intro f γ i k vs runtime guard type room
  obtain ⟨state,segment,created,valid,ready⟩ := make (f := f) (k := k) (vs := vs)
    linked runtime guard type room
  apply Rule.lift (exit := .fall) segment
  dsimp only [concrete]
  iintro H
  imod issue created ready $$ H with ⟨W,R⟩
  imodintro
  iframe W R
  ipureintro
  exact ⟨rfl,rfl,created,ready.live valid⟩

theorem destroy {p : Program} (linked : Header.Linked library p) : Destroy p concrete := by
  intro γ m s xs k vs live room
  dsimp only [concrete] at live ⊢
  apply Rule.inspect (representation.ready live.1)
  intro ready
  obtain ⟨state,segment,retired,valid⟩ :=
    endPath (k := k) (vs := vs) linked ready live.2.1 room
  apply Rule.lift (exit := .fall) segment
  iintro H
  imod representation.retire ready.layout retired.other retired.runtime $$ H with W
  imodintro
  iframe W
  ipureintro
  exact ⟨rfl,rfl,retired,valid⟩

end Theseus.Applications.Nodes
