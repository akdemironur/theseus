import InspectGuardMove
import InspectGuardPop
import GuardLink
import tests.framework.KernelDeps

/-! Install the existing providers only after the two open client proofs.
Compare to the earlier judgments while excluding the prior results. -/
namespace InspectGuard
open Theseus Logic Framework Framework.Automatic

theorem Move.complete : Complete Campaign.program 27 :=
  Move.client (Applications.Owner.implementation GuardMove.header)

theorem Pop.complete : Complete GuardPop.program 39 :=
  Pop.client (Applications.Nodes.implementation GuardPop.header)

theorem Move.verified : VerifiedMain Campaign.program (· = 27) (fun _ => False) :=
  Move.complete.verified

theorem Pop.verified : VerifiedMain GuardPop.program (· = 39) (fun _ => False) :=
  Pop.complete.verified

#print axioms Move.complete
#print axioms Pop.complete
#print axioms Move.verified
#print axioms Pop.verified

open Lean Tests

private def count (key : Name) : Lean.Expr → Nat
  | .const n _ => if n == key then 1 else 0
  | .app f a => count key f + count key a
  | .lam _ _ b _ | .proj _ _ b | .mdata _ b => count key b
  | .letE _ _ v b _ => count key v + count key b
  | _ => 0

private def direct (client : Name) (uses : List (Name × Nat)) : CoreM Unit := do
  let .thmInfo info ← getConstInfo client | throwError "missing client"
  for (key,wanted) in uses do
    let n := count key info.value
    unless n == wanted do throwError "{client} uses {key} {n} times instead of {wanted}"
    logInfo m!"{client} uses {key} {n} times"

private def openImports (env : Environment) (src : Name) : CoreM Unit := do
  let mut todo := [src]
  let mut seen : NameSet := {}
  while let name :: rest := todo do
    todo := rest
    if seen.contains name then continue
    seen := seen.insert name
    if [`GuardLink,`GuardResults,`GuardWitness,`GuardAlternatives,`Theseus.Applications.Owner,
        `Theseus.Applications.ChainAPI].contains name then throwError "unexpected import {name}"
    let some n := env.header.moduleNames.idxOf? name | throwError "missing import {name}"
    for dep in env.header.moduleData[n]!.imports do todo := dep.module :: todo

private def verify (env : Environment) (ns old provider : Name) (need : List Name) : CoreM Unit := do
  let excluded := [`GuardMove.routed,`GuardPop.routed,`GuardMove.client,`GuardPop.client,
    `GuardMove.complete,`GuardPop.complete,`GuardMove.verified,`GuardPop.verified,`GateJoin,
    ``Move.omitReceiver,``Pop.omitCell,``Applications.Owning.get,``Applications.Lists.pop,
    ``Theseus.run,``Logic.adequacy,`GuardPop.extract,`GuardPop.restore]
  let required := [``selected,``resolve,``Occurrence.At.unique,``Tests.Diagnostics.DiagnosticSite.bind,
    ``Right.short,``Right.more,``Automatic.Expression.gate,``Run.branch,``Run.inner,
    ``Take.restore,``Take.rule] ++ need
  for suffix in [`client,`complete,`verified] do
    let current := ns ++ suffix
    unless (← getConstInfo current).type == (← getConstInfo (old ++ suffix)).type do
      throwError "changed judgment {current}"
    let blocked := if suffix == `client then [`Theseus.Applications.Owner,`Theseus.Applications.Nodes]
                   else []
    let installed := if suffix == `client then [] else [ns ++ `client,provider,old ++ `header]
    checkPass env [current] (excluded ++ blocked) (required ++ installed)
    logInfo m!"matched {current} with {old ++ suffix}"

set_option maxHeartbeats 14000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  openImports env `InspectGuardMove
  openImports env `InspectGuardPop
  for (root,skips,calls,operation) in [
      (``Move.client,1,3,``GuardMove.observeGet),(``Pop.client,2,1,``GuardPop.consume)] do
    direct root [(``Right.short,skips),(``Right.more,1),(``selected,skips+1),(``resolve,skips+1),
      (operation,calls),(``Take.restore,skips)]
  verify env `InspectGuard.Move `GuardMove ``Applications.Owner.implementation
    [``Move.entry,``Move.first,``Move.second,``GuardMove.observeGet,``GuardMove.lend,
     ``Applications.Owning.move,``Applications.Owning.cleanup]
  verify env `InspectGuard.Pop `GuardPop ``Applications.Nodes.implementation
    [``Pop.entry,``Pop.first,``Pop.inner,``Pop.outer,``GuardPop.consume,``GuardPop.lendOutput,
     ``GuardPop.lendCell,``Applications.Lists.empty,``Applications.Lists.discharge,``Frame.update]
end InspectGuard
