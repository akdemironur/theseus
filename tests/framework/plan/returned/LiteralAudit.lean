import ReturnLiteral
import MixOwnerAll
import JoinOwnerWitness
import tests.framework.KernelDeps

namespace Campaign
open Theseus Tests Framework.Automatic Library.Unique

theorem literalVerified : Logic.VerifiedMain program (· = 27) (fun _ => False) :=
  (literal (Applications.Owner.implementation GateJoin.header)).verified

theorem literalOutcome (o : Outcome) : OutcomeOf program o ↔ o = .normal 27 :=
  ⟨literalVerified.only, fun eq => eq.symm ▸ GateJoin.witness⟩

#print axioms literal
#print axioms literalVerified
#print axioms literalOutcome

set_option maxHeartbeats 16000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← Lean.getEnv
  checkPass env [``literal]
    [``GateJoin.client, ``MixOwner.combined, ``GateJoin.witness, ``MixOwner.guarded,
      ``Run.innerExpression, ``MixOwner.direct, `Theseus.Applications.Owner]
    [``MixOwner.call, ``MixOwner.checked, ``GateJoin.gate, ``Run.inner, ``Right.short, ``Right.more]
  checkPass env [``MixOwner.combined] [``literal] [``MixOwner.checked, ``GateJoin.gate]
  checkPass env [``literalOutcome] [``GateJoin.verified, ``MixOwner.combined]
    [``literal, ``GateJoin.witness, ``Applications.Owner.implementation, ``GateJoin.header]

end Campaign
