import StackFinal
import LiveCalls
import tests.framework.PackageScope

/-! Inspect the final outcome proof downstream of the installed entry.
The positive execution only supplies the reverse implication. -/
namespace StackCase.ResultAudit
open Lean Meta Theseus Tests Framework Framework.Finite Logic

#print axioms StackCase.caller
#print axioms BitStack.operations
#print axioms StackCase.linked
#print axioms onlyWitnessed
#print axioms StackCase.classified
#print axioms BitStack.witness

open BitStack.LiveCalls (peel)

private def inspectResult (proof : Lean.Expr) : MetaM Unit := do
  let term ← peel 256 proof
  unless term.isAppOfArity ``onlyWitnessed 4 do throwError "expected onlyWitnessed"
  let #[p,answer,safe,seen] := term.getAppArgs | throwError "missing outcome arguments"
  unless (← peel 256 p).isConstOf ``BitStack.program &&
      (← isDefEq answer (toExpr (20120111 : Int))) do throwError "wrong stack outcome"
  let main ← peel 256 safe
  unless main.isAppOfArity ``Certified.main 7 do throwError "expected Certified.main"
  unless (← peel 256 main.appArg!).isConstOf ``StackCase.linked do
    throwError "changed live certificate"
  unless (← peel 256 seen).isConstOf ``BitStack.witness do
    throwError "changed live witness"

/-- Both controls keep the requested proof available in a dead binding.
    Require the kernel to accept the modified term at the same type before
    crediting a rejection for the intended reason. -/
private def reject (ty altered : Lean.Expr) (role : String) : MetaM Unit := do
  let env ← getEnv
  let .ok actual := Kernel.check env {} altered | throwError "ill-typed {role} control"
  unless Kernel.isDefEqGuarded env {} actual ty do throwError "changed type for {role}"
  try
    inspectResult altered
  catch ex =>
    if (← ex.toMessageData.toString) == "changed live " ++ role then return
    throw ex
  throwError "accepted proxy for {role}"

private def controls (proof ty : Lean.Expr) : MetaM Unit := do
  let term ← peel 256 proof
  let main ← peel 256 term.appFn!.appArg!
  let cert := mkConst ``StackCase.linked
  let seen := mkConst ``BitStack.witness
  -- Reconstruct the identical certificate through its field projections.
  let fields ← #[``Certified.allKeys, ``Certified.linked, ``Certified.operations,
    ``Certified.sequences, ``Certified.main, ``Certified.safe].mapM fun f => mkAppM f #[cert]
  let proxy ← mkAppM ``Certified.mk fields
  let replaced := mkApp main.appFn! (mkLet `unused (← inferType cert) cert proxy)
  reject ty (mkApp (mkApp term.appFn!.appFn! replaced) seen) "certificate"
  -- Recover the same normal outcome via a separate classification proof.
  let normal ← mkAppM ``Outcome.normal #[term.getAppArgs[1]!]
  let iff ← mkAppM ``Certified.exactResult #[cert,seen,normal]
  let viaResult ← mkAppM ``Iff.mpr #[iff, ← mkEqRefl normal]
  reject ty (mkApp term.appFn! (mkLet `unused (← inferType seen) seen viaResult)) "witness"

set_option maxHeartbeats 16000000 in
run_meta do
  let env ← getEnv
  let prior := [`BitStack.caller,`BitStack.linked,`BitStack.classified,`BitStack.exactResult,
    `StackCase.result,`Theseus.Applications,``Certified.exactResult]
  checkPackage env [`LiveCalls,`StackBody,`StackOpen,`OpenModel,`OpenProvider,`StackProgram,`StackHeader,
    `EntryLink,`StackInstall,`OpenWitness,`StackFinal] [``StackCase.classified]
  checkParts env [`Theseus.Framework.Finite,`Theseus.Framework.FiniteAPI,`Theseus.Framework.FiniteMode,
    `Theseus.Framework.FiniteSequence,`Theseus.Framework.FiniteClient,`Theseus.Framework.FiniteLink,
    `Theseus.Framework.FiniteOutcome,`Theseus.Framework.FiniteWitness,
    `Theseus.Framework.PublicEntry,`EntryLink] [`StackCase,`BitStack]
    [``onlyWitnessed,``PublicEntry.begin,``Certified.project]
  let hidden := [``BitStack.witness,``run,``initial_sound,`Theseus.Library.Execution] ++ prior
  checkPass env [``BitStack.operations] ([``BitStack.program,`StackCase] ++ hidden)
    [``BitStack.header,``BitStack.api,``Direct.prove,``Definition.link,``Ready.ret,``Ready.scope,
     ``Ready.take,``Ready.pass,``quotient,``remainder,``Source.Updates.assign]
  checkPass env [``StackCase.caller] ([``BitStack.program,``BitStack.header,``BitStack.operations,
      ``StackCase.linked,``Direct.prove,``Provider.expose] ++ hidden)
    [``BitStack.api,``StackCase.body,``Interface,``PublicEntry.begin,``Source.Main.begin,
     ``Source.Main.call,``Source.Resume.call,``Source.Finish.ret]
  checkPass env [``StackCase.linked] hidden
    [``StackCase.caller,``BitStack.operations,``Provider.owned,``PublicEntry.begin,
     ``Certified.project,``ExactEntry.dispatch,``Provider.prefix,``Sound.invariant]
  checkPass env [``BitStack.witness] ([`StackCase,``BitStack.api,``BitStack.operations,
      ``BitStack.header] ++ prior) [``BitStack.program,``Library.Execution.witness]
  checkPass env [``StackCase.classified] prior [``onlyWitnessed,``VerifiedMain.only,
    ``Certified.main,``StackCase.linked,``BitStack.witness]
  let .thmInfo ci ← getConstInfo ``StackCase.classified | throwError "missing classification"
  inspectResult ci.value
  controls ci.value ci.type
  logInfo "StackCase.classified checked the installed main proof and independent execution witness"
  logInfo "rejected same-type certificate and witness proxies with dead references"

end StackCase.ResultAudit
