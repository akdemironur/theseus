import Theseus.Applications.OwnerBasic
import Theseus.Framework.Discharge

noncomputable section
namespace Theseus.Applications.Owner
open Logic Logic.Indexed Library Library.Unique Framework Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {γ : GName} {s : Unique.Site} {q : Point}

def receiverSite (s : Unique.Site) : OneField.Site := ⟨cls,s.id,field,s.root,s.member⟩

theorem live (ok : Ready m s q) :
    ScalarMember.Live m (receiverSite s) (.ptr .int) (.ptr (baseAddress q)) := by
  rw [← addressValue]
  exact ⟨ok.layout.nz,ok.layout.before,ok.layout.header,ok.cell⟩

theorem destroy (link : Header.Linked library p) : Destroy p representation := by
  intro γ m s h k vs valid room
  apply Rule.inspect (inspect valid)
  intro ready
  have source := live ready
  have target := validTarget ready.target
  have full := (record.covers (q := targetOf h) ready.layout).append (payload.covers (h := h) ready.target)
  have gone := source.discharge target
  apply Expired.revoke (gone := gone) (rt := ready.runtime) (covers := full)
  · apply ScalarMember.finalizer ((cpp_select% (definition library dtorName)).link link)
      source target rfl rfl rfl room
    have cell := source.enter
    have active := source.retained target
    repeat' cpp_field_step
  · dsimp only [Unique.View.own,representation,handle]
    exact (sep_mono_right payload.asset.2).trans (tickets.append _ _).2
  · cpp_gather
    refine ⟨rfl,rfl,gone.scopes,gone.runtime ready.runtime,gone.size,?_,gone.expired,gone.other⟩
    exact gone.holes _ (Nat.le_refl _) (by rw [gone.size]; omega)

end Theseus.Applications.Owner
