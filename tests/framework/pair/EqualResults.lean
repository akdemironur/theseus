import EqualLink
import EqualWitness
import AccumulatorResults
import ClientBA

/-! The comparisons are for the two fixed mains. The old single field and
the shifted BA method still spell advance the same way as the substitute. -/
namespace Accumulator.Client.Capacity
open Theseus Theseus.Logic Theseus.Framework

theorem stepExact (o : Outcome) : OutcomeOf Pair.equalStep o ↔ o = .normal 4 :=
  ⟨stepVerified.only,fun h => h.symm ▸ stepWitness⟩

theorem refuseExact (o : Outcome) : OutcomeOf Pair.equalRefuse o ↔ o = .normal 10 :=
  ⟨refuseVerified.only,fun h => h.symm ▸ refuseWitness⟩

theorem outcomes (o : Outcome) :
    (OutcomeOf Pair.equalStep o ↔ OutcomeOf Pair.clientStepA o) ∧
    (OutcomeOf Pair.equalRefuse o ↔ OutcomeOf Pair.clientRefuseA o) :=
  ⟨(stepExact o).trans (stepA_exact o).symm,(refuseExact o).trans (refuseA_exact o).symm⟩

theorem charges :
    (Complete Pair.clientStepA 4 7 ∧ Complete Pair.equalStep 4 7) ∧
    (Complete Pair.clientRefuseA 10 8 ∧ Complete Pair.equalRefuse 10 8) :=
  ⟨⟨Single.stepComplete,stepComplete⟩,Single.refuseComplete,refuseComplete⟩

theorem costDrift :
    stepLifetime.installed.blocks.size = Single.stepLifetime.installed.blocks.size ∧
    refuseLifetime.installed.blocks.size = Single.refuseLifetime.installed.blocks.size ∧
    Double.stepLifetime.installed.blocks.size ≠ 1 + 4 ∧
    Double.refuseLifetime.installed.blocks.size ≠ 1 + 4 := by
  rw [stepLifetime.slots,Single.stepLifetime.slots,refuseLifetime.slots,
    Single.refuseLifetime.slots,Double.stepLifetime.slots,Double.refuseLifetime.slots]
  decide

theorem contents :
    (stepLifetime.installed.load (.loc stepLifetime.site.field) = .ok (.num 7)) ∧
    (refuseLifetime.installed.load (.loc refuseLifetime.site.field) = .ok (.num 1)) ∧
    (Single.stepLifetime.installed.load (.loc Single.stepLifetime.site.field) = .ok (.num 3)) ∧
    (Single.refuseLifetime.installed.load (.loc Single.refuseLifetime.site.field) = .ok (.num 9)) :=
  ⟨rfl,rfl,rfl,rfl⟩

private def updateOp (f : Func) : String :=
  match (Occurrence.Node.stmt f.body).atPath [0,1,0] with
  | some (.expr (.binary _ op _ _)) | some (.expr (.unary _ op _ _)) => op
  | _ => ""

theorem stale :
    Equal.advance.key = advanceDef.key ∧ Equal.advance.signature = advanceDef.signature ∧
    updateOp Equal.advance.fn = "--" ∧ updateOp advanceDef.fn = "=" ∧
    ¬ Header.Linked Pair.a Pair.equalStep ∧ ¬ Header.Linked Pair.equalA Pair.clientRefuseA := by
  refine ⟨rfl,rfl,rfl,rfl,?_,?_⟩
  · intro link
    have bad : some "--" = some "=" :=
      congrArg (Option.map updateOp) (link.function advanceDef.found)
    contradiction
  · intro link
    have bad : some "=" = some "--" :=
      congrArg (Option.map updateOp) (link.function Equal.advance.found)
    contradiction

def shifted := cpp_select%
  (select Pair.clientBA_declarations (.method "Accumulator" "advance") (some "bool () noexcept"))
def shiftedField := cpp_select% (field Pair.clientBA_declarations "Accumulator" "value")

private def guardField (f : Func) : String :=
  match (Occurrence.Node.stmt f.body).atPath [0,0,0,0,0] with
  | some (.expr (.member _ _ id)) => id
  | _ => ""

theorem moved :
    shifted.key = Equal.advance.key ∧ shifted.signature = Equal.advance.signature ∧
    Pair.clientBA.funcs[6]? = some shifted.fn ∧
    shiftedField.field.id = "d6" ∧ Equal.capacity.field.id = "d1" ∧
    guardField shifted.fn = shiftedField.field.id ∧
    guardField Equal.advance.fn = Equal.capacity.field.id ∧
    shiftedField.field.id ≠ Equal.capacity.field.id ∧
    ¬ Header.Linked Pair.a Pair.clientBA ∧ ¬ Header.Linked Pair.equalA Pair.clientBA := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,by decide,?_,?_⟩
  · intro link
    have bad : some "d6" = some "d1" :=
      congrArg (Option.map guardField) (link.function advanceDef.found)
    contradiction
  · intro link
    have bad : some "d6" = some "d1" :=
      congrArg (Option.map guardField) (link.function Equal.advance.found)
    contradiction

/-- Requiring positive capacity would exclude refusal. Specifying only a
Boolean result, even with the correct next field, could admit false success. -/
theorem stronger :
    ¬ ∀ n, Bound n → 0 < Equal.remaining n :=
  fun h => (by decide : ¬ 0 < Equal.remaining 10) (h 10 (by unfold Bound; decide))

theorem weaker :
    ¬ ∀ (n r : Int) (v : Value), Bound n → r = Equal.spend (Equal.remaining n) →
      (v = .num 0 ∨ v = .num 1) → v = response n := by
  intro h
  have bad : Value.num 1 = Value.num 0 :=
    h 10 0 (.num 1) (by unfold Bound; decide) rfl (.inr rfl)
  exact (by decide : (1 : Int) ≠ 0) (Value.num.inj bad)

theorem incompatible :
    ¬ VerifiedMain Pair.equalRefuse (· = 2) (fun _ => False) :=
  fun bad => (by decide : (10 : Int) ≠ 2) (Outcome.normal.inj (bad.only refuseWitness))

#print axioms stepExact
#print axioms refuseExact
#print axioms outcomes
#print axioms charges
#print axioms costDrift
#print axioms contents
#print axioms stale
#print axioms moved
#print axioms stronger
#print axioms weaker
#print axioms incompatible
end Accumulator.Client.Capacity
