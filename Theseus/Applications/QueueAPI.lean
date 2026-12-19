import Theseus.Applications.QueueEnd
import Theseus.Applications.QueueBuild
import Theseus.Applications.QueueTransitions

/-! A public certificate for every translation unit linked against the
selected header. All five operations share the same physical layout,
indexed ownership and abstract FIFO model. -/
noncomputable section
namespace Theseus.Applications.Bounded
open Logic Logic.Indexed Library Library.Queue Library.Circular Framework Iris Iris.BI
local bi (IProp CppGF)

theorem construct {p : Program} (link : Header.Linked library p) :
    ConstructWith Certified p concrete := by
  intro f γ g cells i arg cap k vs type ptr count r pos limit room
  have action := build link type ptr count r room
  have ready := Fresh.ready r cells
  have live : Live f.site cells.length (f.after cells.length) :=
    ⟨ready.layout,Fresh.after_range r,limit⟩
  have made := f.constructed cells.length
  refine Certified.lift (e := .fall) (out := f.after cells.length) (action k vs) ?_
  dsimp only [concrete,representation]
  iintro ⟨W,A⟩
  imod recordTickets.issue made ready $$ W with ⟨W,H,S⟩
  imodintro
  iframe W
  isplitr
  · ipureintro
    exact ⟨rfl,rfl,made,live⟩
  iexists Buffer.borrow cells cells.length
  iframe H S
  isplitr
  · ipureintro
    exact Represents.borrow rfl pos
  dsimp only [Buffer.borrow,Fresh.site]
  iexact A

theorem certified {p : Program} (link : Header.Linked library p) : CertifiedSpec p concrete :=
  ⟨construct link,push link,pop link,size link,destroy p⟩

theorem implementation {p : Program} (link : Header.Linked library p) : Spec p concrete :=
  (certified link).sequential

end Theseus.Applications.Bounded
