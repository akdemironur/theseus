import SeriesQuery
import PublicTrace
import RecurrenceSeriesCall
import Theseus.Logic.Normal

noncomputable section
namespace PublicCalls.Example
open Theseus Theseus.Tests Theseus.Tests.RecurrenceSource Theseus.Tests.RecurrenceSeries
open Theseus.Logic Theseus.Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

theorem provide (n : Nat) (bound : n ≤ 50000) :
    Contract program method.key n (result (answer n)) := by
  intro m γ k vs runtime nz room phase i order stack gathered
  have rule := invocation γ runtime nz bound room phase iprop(emp) i order stack gathered
  apply rule.consequence (BIBase.Entails.refl _)
  intro e out ev
  dsimp only [Result.post]
  iintro ⟨%facts,_⟩
  ipureintro
  exact facts

theorem complete : Complete program (thenResult (result 8) (result 40)) :=
  pending (provide 3 (by decide)) (provide 8 (by decide))

theorem safe : NormalResult program 40 := complete.verified.normal

theorem bill :
    (thenResult (result 8) (result 40)).slots = 6 ∧
    (thenResult (result 8) (result 40)).events 1 = [] := ⟨rfl,rfl⟩

#print axioms provide
#print axioms complete
#print axioms safe
#print axioms bill
end PublicCalls.Example
