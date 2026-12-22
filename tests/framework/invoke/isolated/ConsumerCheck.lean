import tests.framework.invoke.Check

/-! Check the open import closure first. The provider worker sees its own
    concrete view and supplies the generated operation and the witness. The
    final installation must use the separately compiled caller. -/
namespace InvokeCases.Isolated
open Lean Theseus.Tests

private def importsOf (env : Environment) (file : Name) : CoreM (List Name × NameSet) := do
  let mut graph : Std.HashMap Name (List Name) := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    graph := graph.insert mod (data.imports.toList.map (·.module))
  let some direct := graph[file]? | throwError "absent module {file}"
  let mut seen : NameSet := {}
  let mut work := direct
  while let mod :: rest := work do
    work := rest
    if seen.contains mod then continue
    seen := seen.insert mod
    let some more := graph[mod]? | throwError "unresolved import {mod}"
    work := more ++ work
  return (direct.filter (· != `Init), seen)

def check (file linkFile worker view job isolated : Name)
    (inputs allowed required forbid siblings : List Name) : MetaM Unit := do
  let caller := isolated ++ `caller
  let linked := isolated ++ `verified
  let exactResult := isolated ++ `outcome
  let installed := isolated ++ `installed
  let safe := isolated ++ `safe
  let env ← getEnv
  let generated := job ++ `caller
  for (root,expect) in [(caller,file),(generated,worker),(installed,linkFile),
      (linked,linkFile),(safe,linkFile),(exactResult,linkFile)] do
    let some i := env.getModuleIdxFor? root | throwError "missing caller {root}"
    unless env.header.moduleNames[i.toNat]! == expect do throwError "wrong caller owner {root}"
  let (direct,seen) ← importsOf env file
  unless direct == inputs do throwError "{file} has different direct imports {direct}"
  for mod in seen do
    if (`Theseus.Library).isPrefixOf mod || (`Theseus.Applications).isPrefixOf mod then
      unless (inputs ++ allowed).contains mod do throwError "{file} exposes {mod}"
    else unless [`Init,`Lean,`Std,`Batteries,`Lake,`Qq,`Iris,`Theseus].any (·.isPrefixOf mod) &&
        !((`Theseus.Trial).isPrefixOf mod) do throwError "{file} imports {mod}"
  -- The same generated worker is a real counterexample to this tighter import policy.
  let (_,ordinary) ← importsOf env worker
  unless ordinary.contains view && !seen.contains view do throwError "view isolation control {view}"
  unless ← Meta.isDefEq (← getConstInfo caller).type (← getConstInfo generated).type do
    throwError "different client type {caller}"
  let witness := job ++ `witness
  let proofs := [`Theseus.Library.Execution.witness, witness]
  let blocked := [generated, job ++ `verified, job ++ `safe, job ++ `outcome, job ++ `installed] ++ forbid
  for old in [job ++ `verified, job ++ `safe, job ++ `outcome, job ++ `installed] do
    if env.contains old then throwError "prior installation is visible {old}"
  let privateNames := [job, `Theseus.Applications.Owner, `Theseus.Library.Queue.concrete,
    `InvokeCases.pointerView, `InvokeCases.circular, `Theseus.run] ++ proofs
  checkModules env [file] privateNames [caller]
  checkPass env [caller] privateNames required
  checkModules env [linkFile] blocked [caller, installed, linked, safe, exactResult]
  checkPass env [installed] (caller :: blocked ++ proofs) ([job ++ `body,job ++ `linked] ++ siblings)
  checkPass env [linked] (blocked ++ proofs) [caller, installed, job ++ `body]
  checkPass env [safe] (blocked ++ proofs) [linked, ``Theseus.Logic.adequacy]
  checkPass env [witness] [caller, linked, installed, job ++ `body, `Theseus.Logic.VerifiedMain]
    [`Theseus.Library.Execution.witness]
  checkPass env [exactResult] blocked [linked, witness, `Theseus.Logic.VerifiedMain.only]

  logInfo m!"checked isolated caller {caller}, installation and outcome"

end InvokeCases.Isolated
