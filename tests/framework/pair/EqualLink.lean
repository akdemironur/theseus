import EqualBindings
import EqualLifetime
import Theseus.Logic.Normal

/-! Bind the changed initializer to each actual local declaration. The two
client theorems see only their previous public premises and charges. -/
noncomputable section
namespace Accumulator.Client.Capacity
open Theseus Theseus.Logic Theseus.Framework Equal Single
open scoped Theseus.CoreLife.Validator

local macro "capacity_ctor " p:term:arg s:term:arg : tactic =>
  `(tactic| (
    apply Construction.execute (cpp_select% (construction $p
      (.seq [($s).plan.declare ($s).names])))
    case start => intros; rfl'
    case arg => cpp_ctor_argument
    case launch => intros; lifetime_eq
    case body =>
      apply initialized ($s).plan.start
      case read => cpp_ctor_argument
      case bound => unfold Bound; decide
      case plan => intros; rfl'
      case ok => lifetime_eq
      all_goals rfl
    case notMain => decide
    case release => lifetime_eq
    case install => first | lifetime_eq | rfl'
    case done => intros; rfl'))

theorem stepConstruct :
    Exec Pair.equalStep (.seq [one.plan.declare one.names]) before
      (installed one.plan.id (remaining one.plan.start)) := by
  capacity_ctor Pair.equalStep one

theorem refuseConstruct :
    Exec Pair.equalRefuse (.seq [two.plan.declare two.names]) before
      (installed two.plan.id (remaining two.plan.start)) := by
  capacity_ctor Pair.equalRefuse two

def stepLifetime : Lifetime Pair.equalStep one.names view one.plan 4 :=
  lifetime stepConstruct rfl

def refuseLifetime : Lifetime Pair.equalRefuse two.names view two.plan 4 :=
  lifetime refuseConstruct rfl

theorem stepComplete : Complete Pair.equalStep 4 7 :=
  stepOpen (Equal.spec oneChecked.link) stepLifetime (by decide)

theorem refuseComplete : Complete Pair.equalRefuse 10 8 :=
  refuseOpen (Equal.spec twoChecked.link) refuseLifetime (by decide)

theorem stepVerified : VerifiedMain Pair.equalStep (· = 4) (fun _ => False) :=
  stepComplete.verified

theorem refuseVerified : VerifiedMain Pair.equalRefuse (· = 10) (fun _ => False) :=
  refuseComplete.verified

theorem stepSafe : NormalResult Pair.equalStep 4 := stepVerified.normal
theorem refuseSafe : NormalResult Pair.equalRefuse 10 := refuseVerified.normal

#print axioms stepConstruct
#print axioms refuseConstruct
#print axioms stepLifetime
#print axioms refuseLifetime
#print axioms stepComplete
#print axioms refuseComplete
#print axioms stepVerified
#print axioms refuseVerified
#print axioms stepSafe
#print axioms refuseSafe
end Accumulator.Client.Capacity
