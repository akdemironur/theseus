import ReturnLink
import ReturnControl
import ReturnWitness
import tests.framework.KernelDeps

namespace Campaign
open Lean Meta Theseus Logic Framework Framework.Automatic Tests

theorem exactResult (o : Outcome) : OutcomeOf program o ↔ o = .normal 42 :=
  ⟨verified.only, fun eq => eq.symm ▸ witness⟩

theorem wrongSuffix : ¬ VerifiedMain program (· = 252) (fun _ => False) := by
  intro wrong
  cases Outcome.normal.inj (wrong.only witness)

#print axioms Inside.deref
#print axioms Inside.returning
#print axioms Run.innerExpression
#print axioms Applications.Owning.getInside
#print axioms exactResult
#print axioms wrongSuffix

private def uses (key : Name) : Lean.Expr → Nat
  | .const n _ => if n == key then 1 else 0
  | .app f a => uses key f + uses key a
  | .lam _ t b _ | .forallE _ t b _ => uses key t + uses key b
  | .letE _ t v b _ => uses key t + uses key v + uses key b
  | .mdata _ t | .proj _ _ t => uses key t
  | _ => 0

private def charge (value : Lean.Expr) : MetaM Unit :=
  lambdaBoundedTelescope value 2 fun _ body => do
    let some step := body.find? (·.isAppOfArity ``Run.innerExpression 16)
      | throwError "missing inner step"
    let args := step.getAppArgs
    let ty ← inferType args[12]!
    let_expr Automatic.Returning _ L p xs n e _ ys cost := ty | throwError "missing return result {ty}"
    let finish ← inferType args[14]!
    let expected ← mkAppM ``Automatic.Cleanup #[L,p,ys,toExpr (2 : Nat)]
    let site ← mkAppM ``Theseus.Info.atLoc #[← mkAppM ``Theseus.Expr.info #[e]]
    let len ← mkAppM ``List.length #[ys]
    unless (← isDefEq len (toExpr (2 : Nat))) && p.isConstOf ``program && (← isDefEq xs ys) && (← isDefEq finish expected) &&
        (← isDefEq n (toExpr (14 : Nat))) && (← isDefEq cost (toExpr (1 : Nat))) &&
        (← isDefEq site (toExpr "case.cpp:7:56")) do
      throwError "mismatched return {ty} or cleanup {finish}"
    logInfo "case.cpp:7:56 starts at 14, spends 1, hands both owners to cleanup costing 2"

set_option maxHeartbeats 22000000 in
run_meta do
  let env ← getEnv
  let .thmInfo decl ← getConstInfo ``caller | throwError "not a theorem"
  for (key,n) in [(``MixOwner.call,3),(``MixOwner.guarded,1),(``MixOwner.checked,4),
      (``GateJoin.gate,2),(``Right.short,1),(``Right.more,1),(``Run.innerExpression,1)] do
    let count := uses key decl.value
    unless count == n do throwError "{key} occurs {count} times, expected {n}"
  charge decl.value
  checkPass env [``caller]
    [``witness,``run,``initial_sound,``Applications.Owning.get,``Applications.Owning.read,
      `Theseus.Applications.Owner,``Run.inner,``Run.ret,``Run.innerCall,``verified,``linked,
     ``MixOwner.direct,``MixOwner.recover,`MixOwner.combined]
    [``Run.branch,``Run.innerExpression,``Inside.deref,``Inside.returning,
      ``Applications.Owning.getInside,``Applications.Owning.nestedStable,``Applications.Owning.borrow,
      ``Applications.Owning.cleanup,``Remaining.empty,``earlyJump,``Arguments.jumpScope,
      ``Join.fork,``Take.rule,``Separation.replay,``Separation.sound,``MixOwner.checked,``program]
  checkPass env [``verified] [``witness,``run] [``caller,``Applications.Owner.implementation,``header]
  checkPass env [``disposal,``witness] [``caller,``linked,``verified,``implementation]
    [``run,``program,``Library.Unique.Events.moved_witness,``initial_sound]
  checkPass env [``exactResult,``wrongSuffix] [] [``verified,``witness,``VerifiedMain.only]
  logInfo "open proof, provider linkage and independent witness checked"

end Campaign
