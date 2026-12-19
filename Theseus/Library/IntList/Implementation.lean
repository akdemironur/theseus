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

theorem issue (born : Created f out) (ready : Ready out f.site []) :
    heap γ f.before ∗ emp ⊢ |==> (heap γ out ∗ representation γ f.site []) := by
  have fresh : ∀ k ∈ (resources f.site []).map Prod.fst,
      False ∨ f.before.blocks.size ≤ k.1 := by
    intro k mem
    rcases resources.member mem with site|inside
    · exact .inr site.1
    · exact (inside_nil inside).elim
  have alloc := heap.exchange (γ := γ) (m := f.before) (out := out) (xs := [])
    (W := fun _ => False) (fun _ _ _ e => e.elim)
    (resources.unique.mpr ⟨ready.sep,ready.distinct⟩) (fun _ _ h => resources.valid ready h)
    fresh (fun j lt _ => born.other j lt) born.runtime
  dsimp only [tickets] at alloc
  iintro H
  imod alloc $$ H with ⟨W,T⟩
  imodintro
  iframe W
  iapply representation.tickets_iff.2 $$ T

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
