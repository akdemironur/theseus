import Theseus.Library.Queue.Borrow
import Theseus.Library.Queue.Destruction
import Theseus.Library.Queue.Methods

/-! One implementation for every program satisfying the native link
certificate. The two callers are independent of this module. -/
noncomputable section
namespace Theseus.Library.Queue
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

theorem destroy_certified (p : Program) : DestroyWith Certified p concrete := by
  intro s γ g n xs m k vs live
  change Live s n m at live
  obtain ⟨out,path,d⟩ := live.layout.destroy (p := p) (k := k) (vs := vs)
  refine Certified.lift (e := .fall) (out := out) path ?_
  dsimp only [concrete]
  iintro H
  imod return_borrow live d $$ H with ⟨W,%cells,%facts,A⟩
  imodintro
  iframe W
  iexists cells
  iframe
  ipureintro
  exact ⟨rfl,rfl,d,facts⟩

theorem destroy_spec (p : Program) : Destroy p concrete :=
  fun s γ g n xs m k vs live => (destroy_certified p s γ g n xs m k vs live).rule

theorem certified {p : Program} (link : Header.Linked library p) : CertifiedSpec p concrete :=
  ⟨construct_certified link,push_certified link,pop_certified link,size_certified link,destroy_certified p⟩

theorem implementation {p : Program} (link : Header.Linked library p) : Spec p concrete :=
  ⟨construct_spec link,push_spec link,pop_spec link,size_spec link,destroy_spec p⟩

end Theseus.Library.Queue
