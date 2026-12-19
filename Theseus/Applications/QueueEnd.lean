import Theseus.Applications.QueueReclaim

noncomputable section
namespace Theseus.Applications.Bounded
open Logic Logic.Indexed Library Library.Queue Library.Circular Framework Iris Iris.BI
local bi (IProp CppGF)

theorem destroy (p : Program) : DestroyWith Certified p concrete := by
  intro s γ g n xs m k vs live
  change Live s n m at live
  obtain ⟨v,h⟩ := shape live.layout
  apply ScalarRecord.certify h
  intro out retired
  have d : Destroyed s m out :=
    ⟨retired.scopes,retired.size,fun j owns => retired.retired j ((footprint s v j).mpr owns),
      fun j away => retired.same j (fun hj => away ((footprint s v j).mp hj))⟩
  have kept := reclaim live d
  dsimp only [concrete,representation]
  iintro ⟨W,%q,%rep,H,A,S⟩
  imod recordTickets.retire live.layout d kept.runtime $$ [$W $H $S] with W
  imodintro
  iframe W
  iexists q.cells
  iframe
  ipureintro
  exact ⟨rfl,rfl,d,rep.extent,kept⟩

end Theseus.Applications.Bounded
