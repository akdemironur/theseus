import CompareCountdownMatch
import EqualLink
import AccumulatorAlternativeLink

/-! Two genuinely available private contracts lose information at the
    last row. Neither can justify the public promise, under any encoding. -/
noncomputable section
namespace Accumulator.Comparison
open Theseus Logic Logic.Indexed Framework Client Client.Capacity Iris Iris.BI
local bi (IProp CppGF)

def positive : Model := {device with allows := fun r => device.allows r && decide (0 < r)}
def loose : Model := {device with replies := fun r => device.replies r ++ [1]}

theorem narrower :
    Methods Pair.equalRefuse Equal.advance.key Equal.get.key concrete positive := by
  have old := selected twoChecked.link
  exact ⟨fun γ m s r i k vs h ok => old.advance γ m s r i k vs h (Bool.and_eq_true_iff.mp ok).1,
    fun γ m s r i k vs h ok => old.get γ m s r i k vs h (Bool.and_eq_true_iff.mp ok).1⟩

theorem weaker :
    Methods Pair.equalRefuse Equal.advance.key Equal.get.key concrete loose := by
  have old := selected twoChecked.link
  refine ⟨?_,old.get⟩
  intro γ m s r i k vs h ok ordinary room
  refine (old.advance γ m s r i k vs h ok ordinary room).consequence .rfl ?_
  intro e out word
  dsimp only [loose]
  iintro ⟨%facts,X⟩
  obtain ⟨⟨z,mem,eq⟩,more⟩ := facts
  iframe X
  ipureintro
  exact ⟨⟨z,List.mem_append_left _ mem,eq⟩,more⟩

theorem strongerPre :
    search positive = none ∧ row positive Equal.remaining 9 = true ∧
    row positive Equal.remaining 10 = false ∧ ∀ f, ¬ Laws positive f := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro f law
  have h : Bound 10 := by unfold Bound; decide
  have observer : 10 - f 10 = 10 := law.observer 10 h
  have allowed := law.input 10 h
  rw [show f 10 = 0 by omega] at allowed
  cases allowed

theorem weakerPost :
    search loose = none ∧ row loose Equal.remaining 9 = true ∧
    row loose Equal.remaining 10 = false ∧ ∀ f, ¬ Laws loose f := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro f law
  have bad : (1 : Int) = 0 := law.output 10 (by unfold Bound; decide) 1
    (List.mem_append_right _ (by simp))
  contradiction

theorem drift :
    search {device with slots := 2} = none ∧
    (∀ f, ¬ Laws {device with slots := 2} f) ∧
    stepLifetime.installed.blocks.size = 1 + 4 ∧
    Double.stepLifetime.installed.blocks.size ≠ 1 + 4 ∧
    refuseLifetime.installed.blocks.size = 1 + 4 ∧
    Double.refuseLifetime.installed.blocks.size ≠ 1 + 4 := by
  refine ⟨rfl,fun _ h => (by decide : (2 : Nat) ≠ 1) h.exactCost,stepLifetime.slots,?_,
    refuseLifetime.slots,?_⟩
  · rw [Double.stepLifetime.slots]; decide
  · rw [Double.refuseLifetime.slots]; decide

theorem footprint :
    search {device with writes := fun _ => true} = none ∧
    (∀ f, ¬ Laws {device with writes := fun _ => true} f) :=
  ⟨rfl,fun _ h => h.footprint 10 (by unfold Bound; decide) rfl rfl⟩

private def operator (fn : Func) : Option String :=
  match (Occurrence.Node.stmt fn.body).atPath [0,1,0] with
  | some (.expr (.binary _ op _ _)) | some (.expr (.unary _ op _ _)) => some op
  | _ => none

theorem stale :
    one.advance.key = advanceDef.key ∧ two.advance.signature = advanceDef.signature ∧
    operator one.advance.fn = some "--" ∧ operator two.advance.fn = some "--" ∧
    operator advanceDef.fn = some "=" ∧
    ¬ Header.Linked Pair.a Pair.equalStep ∧ ¬ Header.Linked Pair.a Pair.equalRefuse := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,?_⟩ <;> intro link
  · have bad : some (some "--") = some (some "=") :=
      congrArg (Option.map operator) (link.function advanceDef.found)
    contradiction
  · have bad : some (some "--") = some (some "=") :=
      congrArg (Option.map operator) (link.function advanceDef.found)
    contradiction

#print axioms narrower
#print axioms weaker
#print axioms strongerPre
#print axioms weakerPost
#print axioms drift
#print axioms footprint
#print axioms stale
end Accumulator.Comparison
