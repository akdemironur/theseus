import AlternativeProvider
import Theseus.Logic.Normal
import AccumulatorBindings
import AccumulatorAlternativeLifetime

/-! The replacement adds one allocation for an additional member,
    accounted for separately from the two unchanged method charges. -/
noncomputable section
namespace Accumulator.Client.Double
open Theseus Theseus.Logic Theseus.Framework Native

theorem stepConstruct :
    Exec Pair.clientStepAlternative (.seq [stepAlternative.plan.declare stepAlternative.names])
      before (installed stepAlternative.plan.id stepAlternative.plan.start) := by
  cpp_construct

theorem refuseConstruct :
    Exec Pair.clientRefuseAlternative (.seq [refuseAlternative.plan.declare refuseAlternative.names])
      before (installed refuseAlternative.plan.id refuseAlternative.plan.start) := by
  cpp_construct

def stepLifetime :
    Lifetime Pair.clientStepAlternative stepAlternative.names Alt.view stepAlternative.plan 5 :=
  lifetime stepConstruct rfl

def refuseLifetime :
    Lifetime Pair.clientRefuseAlternative refuseAlternative.names Alt.view refuseAlternative.plan 5 :=
  lifetime refuseConstruct rfl

#print axioms stepLifetime
#print axioms refuseLifetime

theorem stepComplete : Complete Pair.clientStepAlternative 4 8 :=
  clientStepAlternative (Alt.spec stepAlternative_checked.link) stepLifetime (by decide)

theorem refuseComplete : Complete Pair.clientRefuseAlternative 10 9 :=
  clientRefuseAlternative (Alt.spec refuseAlternative_checked.link) refuseLifetime (by decide)

theorem stepVerified : VerifiedMain Pair.clientStepAlternative (· = 4) (fun _ => False) :=
  stepComplete.verified

theorem refuseVerified : VerifiedMain Pair.clientRefuseAlternative (· = 10) (fun _ => False) :=
  refuseComplete.verified

theorem stepSafe : NormalResult Pair.clientStepAlternative 4 := stepVerified.normal
theorem refuseSafe : NormalResult Pair.clientRefuseAlternative 10 := refuseVerified.normal

#print axioms stepComplete
#print axioms refuseComplete
#print axioms stepSafe
#print axioms refuseSafe
end Accumulator.Client.Double
