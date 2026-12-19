import Theseus.Library.IntList.Methods
import Theseus.Library.IntList.Construct
import Theseus.Library.IntList.Destruct

/-! A single representation and all three public rules for every
translation carrying the linked list header. -/
noncomputable section
namespace Theseus.Library.IntList
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {γ : GName} {f : Fresh} {out : Memory}

theorem construct_spec (link : Header.Linked library p) : Construct p concrete := by
  intro f γ i k vs runtime guard type space
  obtain ⟨out,path,born,guard',ready⟩ := construct (f := f) (k := k) (vs := vs)
    link runtime guard type space
  refine Rule.lift (exit := .fall) (out := out) path ?_
  dsimp only [concrete]
  iintro H
  imod issue born ready $$ H with ⟨W,R⟩
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,born,ready.live guard'⟩

theorem destroy_spec (link : Header.Linked library p) : Destroy p concrete := by
  intro γ m s xs k vs live space
  change Layout m s xs ∧ Guarded m ∧ m.constantFloor = none at live
  dsimp only [concrete]
  apply Rule.inspect (representation.ready live.1)
  intro h
  obtain ⟨out,path,e,guard⟩ := destroy (k := k) (vs := vs) link h live.2.1 space
  refine Rule.lift (exit := .fall) (out := out) path ?_
  iintro H
  imod representation.retire h.layout e.other e.runtime $$ H with W
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,e,guard⟩

theorem implementation (link : Header.Linked library p) : Spec p concrete :=
  ⟨construct_spec link,invoke_spec link,destroy_spec link⟩

end Theseus.Library.IntList
