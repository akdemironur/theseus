import Theseus.Library.Ring.Constructor
import Theseus.Library.Ring.Tickets

/-! The constructor acquires exactly the private record permissions.
Only the slice is lent. The backing owner ticket remains with the caller.
Recover the entire physical range when the private tickets retire. -/
noncomputable section
namespace Theseus.Library.Ring
open Logic Logic.Indexed Circular Iris Iris.BI
local bi (IProp CppGF)

theorem construct_spec {p : Program} (link : Header.Linked library p) :
    Construct p concrete attached := by
  intro f γ cells i left right k vs type args r direct pos limit room
  refine Rule.lift (exit := .fall) (out := f.after cells.length)
    (Fresh.exec link type args r direct pos limit room) ?_
  dsimp only [concrete,attached,representation,ownBuffer]
  iintro ⟨W,A⟩
  imod privateTickets.issue (cells := cells) r $$ W with ⟨W,H,S⟩
  imodintro
  iframe W
  isplitr
  · ipureintro
    exact ⟨rfl,rfl,f.constructed cells.length,Fresh.held r,Fresh.live r pos limit⟩
  iexists Buffer.borrow cells cells.length
  iframe H S
  isplitr
  · ipureintro
    exact Represents.borrow rfl pos
  dsimp only [Buffer.borrow,Fresh.site]
  iexact A

theorem return_borrow {f : Fresh} {n : Nat} {m out : Memory} {γ : GName} {xs : List Int}
    (h : Held f m) (live : Live f.site n m) (d : Destroyed f m out) :
    heap γ m ∗ representation f.site n γ xs ⊢ |==> (heap γ out ∗
      ∃ cells : List Int, ⌜Physical n cells xs ∧ Range out f.base n⌝ ∗ slice γ f.base f.gen cells) := by
  have rt : out.constantFloor = none := by
    simpa [Memory.constantFloor,d.scopes] using live.range.runtime
  have kept : Range out f.base n := by
    obtain ⟨b,hb,rest⟩ := live.range.allocated
    have lt := h.borrowed
    have away : ¬ f.owns f.base.block := by unfold Fresh.owns; omega
    exact ⟨live.range.nz,⟨b,(d.same _ away).trans hb,rest⟩,rt⟩
  unfold representation ownBuffer
  iintro ⟨W,%q,%rep,H,A,S⟩
  imod privateTickets.retire h d rt $$ [$W $H $S] with W
  imodintro
  iframe W
  iexists q.cells
  isplitr
  · ipureintro
    exact ⟨⟨rep.extent,rep.bound,q.head,rep.head,rep.atIndex⟩,kept⟩
  dsimp only [Fresh.site] at *
  iexact A

end Theseus.Library.Ring
