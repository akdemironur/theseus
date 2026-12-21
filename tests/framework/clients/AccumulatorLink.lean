import AccumulatorMethods
import Theseus.Logic.Normal
import AccumulatorBindings
import AccumulatorLifetime

/-! Close each client on its native translation. The application of the
    constructor rule runs the selected source initializer under the
    caller's continuation and checks the exact memory consumed by get. -/
noncomputable section
namespace Accumulator.Client.Single
open Theseus Theseus.Logic Theseus.Framework Native

theorem stepConstruct :
    Exec Pair.clientStepA (.seq [stepA.plan.declare stepA.names]) before
      (installed stepA.plan.id stepA.plan.start) := by
  cpp_construct

theorem refuseConstruct :
    Exec Pair.clientRefuseA (.seq [refuseA.plan.declare refuseA.names]) before
      (installed refuseA.plan.id refuseA.plan.start) := by
  cpp_construct

def stepLifetime : Lifetime Pair.clientStepA stepA.names concrete stepA.plan 4 :=
  lifetime stepConstruct rfl

def refuseLifetime : Lifetime Pair.clientRefuseA refuseA.names concrete refuseA.plan 4 :=
  lifetime refuseConstruct rfl

#print axioms stepLifetime
#print axioms refuseLifetime

theorem stepComplete : Complete Pair.clientStepA 4 7 :=
  clientStepA (spec stepA_checked.link) stepLifetime (by decide)

theorem refuseComplete : Complete Pair.clientRefuseA 10 8 :=
  clientRefuseA (spec refuseA_checked.link) refuseLifetime (by decide)

theorem stepVerified : VerifiedMain Pair.clientStepA (· = 4) (fun _ => False) :=
  stepComplete.verified

theorem refuseVerified : VerifiedMain Pair.clientRefuseA (· = 10) (fun _ => False) :=
  refuseComplete.verified

theorem stepSafe : NormalResult Pair.clientStepA 4 := stepVerified.normal
theorem refuseSafe : NormalResult Pair.clientRefuseA 10 := refuseVerified.normal

#print axioms stepComplete
#print axioms refuseComplete
#print axioms stepSafe
#print axioms refuseSafe
end Accumulator.Client.Single
