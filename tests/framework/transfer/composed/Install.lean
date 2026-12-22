import RecurrenceSeriesCall
import Charge

/-! Installation is elaborated separately under each actual executable. -/
noncomputable section
namespace PublicCalls.Install
open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Tests Theseus.Tests.RecurrenceSource
open Theseus.Tests.RecurrenceSeries Iris Iris.BI
local bi (IProp CppGF)

theorem linked : Header.Linked JoinedHeader.program program :=
  ⟨rfl,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,rfl⟩

theorem series (n : Nat) (bound : n ≤ 50000) :
    Contract program RecurrenceCases.seriesDecl.key n ⟨answer n,3,fun _ => []⟩ := by
  intro m γ k vs runtime nz room phase i order stack gathered
  have rule := invocation γ runtime nz bound room phase iprop(emp) i order stack gathered
  apply rule.consequence (BIBase.Entails.refl _)
  intro e out ev
  dsimp only [Result.post]
  iintro ⟨%facts,_⟩
  ipureintro
  exact facts

#print axioms linked
#print axioms series
end PublicCalls.Install
