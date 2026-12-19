import Theseus.Library.Queue.Constructor
import Theseus.Library.Queue.Record

/-! Acquire all private tickets after a successful construction. The
caller transfers the slice alone, retaining the right to free its
allocation only after recovering all cells. -/
noncomputable section
namespace Theseus.Library.Queue
open Logic Logic.Indexed Circular Iris Iris.BI
local bi (IProp CppGF)

theorem construct_certified {p : Program} (link : Header.Linked library p) :
    ConstructWith Certified p concrete := by
  intro f γ g cells i arg cap k vs type ptr count r pos limit room
  have path := Fresh.exec link type ptr count r room
  have made := f.constructed cells.length
  have ready := Fresh.ready r cells
  have live : Live f.site cells.length (f.after cells.length) :=
    ⟨ready.layout, Fresh.after_range r, limit⟩
  refine Certified.lift (e := .fall) (out := f.after cells.length) (path k vs) ?_
  dsimp only [concrete,representation]
  iintro ⟨W,A⟩
  imod recordTickets.issue made ready $$ W with ⟨W,H,S⟩
  imodintro
  iframe W
  isplitr
  · ipureintro; exact ⟨rfl,rfl,made,live⟩
  iexists Buffer.borrow cells cells.length
  iframe H S
  isplitr
  · ipureintro; exact Represents.borrow rfl pos
  dsimp only [Buffer.borrow,Fresh.site]
  iexact A

theorem construct_spec {p : Program} (link : Header.Linked library p) : Construct p concrete :=
  fun f γ g cells i arg cap k vs type ptr count r pos limit room =>
    (construct_certified link f γ g cells i arg cap k vs type ptr count r pos limit room).rule

theorem return_borrow {s : Site} {n g : Nat} {m out : Memory} {γ : GName} {xs : List Int}
    (live : Live s n m) (destroyed : Destroyed s m out) :
    heap γ m ∗ representation s g n γ xs ⊢ |==> (heap γ out ∗
      ∃ cells : List Int, ⌜cells.length = n ∧ Range out s.base n⌝ ∗ slice γ s.base g cells) := by
  have rt : out.constantFloor = none := by
    simpa [Memory.constantFloor,destroyed.scopes] using live.range.runtime
  have kept : Range out s.base n := by
    obtain ⟨b,hb,rest⟩ := live.range.allocated
    have away : ¬s.ownsBlock s.base.block := fun h =>
      Nat.not_le_of_lt live.layout.borrowed h.1
    exact ⟨live.range.nz,⟨b,(destroyed.same _ away).trans hb,rest⟩,rt⟩
  unfold representation
  iintro ⟨W,%q,%rep,H,A,S⟩
  imod recordTickets.retire live.layout destroyed rt $$ [$W $H $S] with W
  imodintro
  iframe W
  iexists q.cells
  iframe
  ipureintro
  exact ⟨rep.extent,kept⟩

end Theseus.Library.Queue
