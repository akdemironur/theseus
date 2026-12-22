import Lean

/-! Open a checked theorem along a bounded, explicitly named list of direct
proof dependencies. The first name is the new premise. We reuse only its
statement. Every later body must refer directly to the preceding theorem
and to no other member of the path. No generated declarations are installed.
Independent closure checks on the result are still required for indirect
dependencies, allowed assumptions and meaningful use in a particular proof. -/
namespace Theseus.Framework.ProofEdge
open Lean Meta Elab Term

private def closed (e : Lean.Expr) : Bool :=
  !(e.hasLooseBVars || e.hasFVar || e.hasMVar || e.hasLevelParam || e.hasSorry)

private def theoremAt (env : Environment) (name : Name) : MetaM TheoremVal := do
  let some (.thmInfo th) := env.checked.get.find? name
    | throwError "expected a checked theorem at {name}"
  unless th.levelParams.isEmpty && closed th.type do
    throwError "only closed monomorphic theorems are supported at {name}"
  return th

/-- A candidate is an actual lambda over the selected entry proposition.
Substitution under nested binders uses an open local and final abstraction.
The kernel checks the entire result against the independently given target. -/
def build (path : List Name) (expected : Lean.Expr) : MetaM Lean.Expr := do
  let begin ← IO.getNumHeartbeats
  let start ← IO.monoMsNow
  let env ← getEnv
  unless 2 ≤ path.length && path.length ≤ 12 && path.eraseDups == path do
    throwError "expected a simple path of two to twelve theorems"
  let first :: more := path | throwError "empty path"
  unless closed expected do throwError "expected a closed target"
  let entry ← theoremAt env first
  let (proof,last) ← withLocalDeclD `premise entry.type fun arg => do
    let mut previous := first
    let mut body := arg
    let mut result := entry.type
    for name in more do
      let th ← theoremAt env name
      unless closed th.value do throwError "open proof at {name}"
      if th.type.getUsedConstants.any path.contains then
        throwError "path proof in a statement at {name}"
      let direct := th.value.getUsedConstants.toList.filter path.contains
      unless direct == [previous] do
        throwError "missing or ambiguous direct edge from {previous} to {name}"
      let input := body
      body := th.value.replace fun t => if t.isConstOf previous then some input else none
      result := th.type
      previous := name
    return (← mkLambdaFVars #[arg] body,result)
  unless closed proof && proof.isLambda && proof.bindingBody!.hasLooseBVar 0 do
    throwError "premise did not survive abstraction"
  if proof.getUsedConstants.any path.contains then throwError "unabstracted path constant"
  let reduced ← Meta.zetaReduce proof (zetaDelta := false)
  unless reduced.isLambda && reduced.bindingBody!.hasLooseBVar 0 do
    throwError "entry disappears after beta and zeta reduction"
  unless Kernel.isDefEqGuarded env {} (← mkArrow entry.type last) expected do
    throwError "entry or conclusion changed"
  let mid ← IO.getNumHeartbeats
  let checkStart ← IO.monoMsNow
  let .ok ty := Kernel.check env {} proof | throwError "kernel rejected abstracted proof"
  unless Kernel.isDefEqGuarded env {} ty expected do throwError "unexpected kernel type"
  let stop ← IO.getNumHeartbeats
  let endTime ← IO.monoMsNow
  if stop - begin > 2_000_000 * 1000 then throwError "proof abstraction heartbeat limit"
  logInfo m!"{path.length-1} direct edges from {first} to {path.getLast!}\n\
    abstraction {checkStart-start} ms {mid-begin} raw heartbeats\n\
    kernel validation {endTime-checkStart} ms {stop-mid} raw heartbeats"
  return proof

elab "cpp_abstract_edge% " "[" xs:ident,+ "]" : term <= expected => do
  let names ← xs.getElems.toList.mapM fun id => realizeGlobalConstNoOverloadWithInfo id.raw
  build names (← instantiateMVars expected)

end Theseus.Framework.ProofEdge
