import Theseus.Library.Mini.MoveConstruct
import Theseus.Library.Mini.MovePair

/-! All the old table and element permissions transfer as a single
batch. Only fresh object keys are issued, with the donor's own field
permissions returned for its empty state. -/
namespace Theseus.Library.Mini.Transfer
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

theorem moved_exchange {γ : GName} {t : Site} {r : State} {f : Fresh} {out : Memory}
    (donor : Ready f.before t r) (step : Moved f t out) (left : Ready out f.site r)
    (right : Ready out t (State.empty r.plan))
    (independent : ∀ j, r.owns f.site j → ¬(State.empty r.plan).owns t j) :
    heap γ f.before ∗ representation γ t r ⊢ |==>
      (heap γ out ∗ pair concrete γ f.site r t (State.empty r.plan)) := by
  have update := heap.exchange (γ := γ) (resources.covers donor)
    (both.unique left right independent) (fun _ _ => both.valid left right)
    (by
      intro _ mem
      rcases both.member mem with (site|dyn)|old
      · exact .inr site.1
      · exact .inl (.inr dyn)
      · exact .inl (donor_after old))
    (fun j lt no => step.other j lt (fun hit => no (.inl hit))) step.runtime
  unfold representation
  iintro ⟨W,R⟩
  imod update $$ [$W $R] with ⟨W,T⟩
  imodintro
  ihave P := pair.tickets_iff.2 $$ T
  iframe

theorem constructor {p : Program} (link : Header.Linked library p) : Constructor p concrete := by
  intro γ f t r i arg k vs type live ref space
  rw [show concrete.own = representation from rfl]
  refine Rule.inspect (representation.read (m := f.before) (s := t) (q := r) (phase := .live) live) ?_
  intro donor
  obtain ⟨out,run,step,left,right⟩ := construct (k := k) (vs := vs) link type donor ref space
  have sep := apart_after (s := f.site) donor (fun _ hit hit' =>
    Nat.not_lt_of_ge hit.1 (donor.present (.inl (.inl hit'))))
  refine Rule.lift (out := out) (exit := .fall) (word := []) run ?_
  unfold moved
  iintro ⟨W,R⟩
  imod moved_exchange donor step left right sep $$ [$W $R] with ⟨W,P⟩
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,step,left.layout,right.layout,sep⟩

end Theseus.Library.Mini.Transfer
