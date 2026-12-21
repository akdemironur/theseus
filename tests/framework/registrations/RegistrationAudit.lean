import RegistrationBefore
import RegistrationAfter
import tests.framework.KernelDeps

namespace History.Registration
open Theseus.Tests Lean

def active : Snapshot := getter_snapshot%

theorem before : Before.snapshot = ⟨[],``manualA,``manualB⟩ := rfl
theorem after : After.snapshot = ⟨[``Observers.loadA,``movedRead],``installedA,``installedB⟩ := rfl
theorem current : After.snapshot = active := rfl

/-- This gate only admits an unchanged ordered table and both selected
    providers. It supplies no evidence about a replayed conclusion. -/
def Matches (saved : Snapshot) : Prop := saved = active

theorem reject : ¬ Matches Before.snapshot := by
  unfold Matches
  rw [before,← current,after]
  decide

theorem staleRules : ¬ Matches { After.snapshot with rules := Before.snapshot.rules } := by
  unfold Matches
  rw [before,← current,after]
  decide

theorem staleInstances : ¬ Matches { Before.snapshot with rules := After.snapshot.rules } := by
  unfold Matches
  rw [before,← current,after]
  decide

theorem reordered : ¬ Matches { After.snapshot with rules := After.snapshot.rules.reverse } := by
  unfold Matches
  rw [← current,after]
  decide

private def importsOf (env : Environment) (n : Name) : CoreM (Array Name) := do
  let some idx := env.header.moduleNames.idxOf? n | throwError "missing module {n}"
  return env.header.moduleData[idx]!.imports.map (·.module)

private def proofOf (n : Name) : CoreM Lean.Expr := do
  let info ← getConstInfo n
  let some proof := info.value? (allowOpaque := true) | throwError "missing proof {n}"
  return proof

/-- Unfolding the abbreviation contributes one identity cast. Strip that
    cast and eta expansion only. No reduction by proof irrelevance. -/
private def applied (n claim : Name) (term expected : Lean.Expr) : CoreM Unit := do
  let term := if term.isAppOfArity ``id 2 && term.appFn!.appArg!.isConstOf claim then
      term.appArg! else term
  unless term.eta == expected do throwError "unexpected application at {n}: {term.eta}"
  logInfo m!"{n} uses {term.eta}"

set_option maxHeartbeats 6000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let base ← importsOf env `RegistrationBefore
  unless (← importsOf env `RegistrationImport) == base &&
      (← importsOf env `RegistrationAfter) == base.push `RegistrationImport &&
      base.contains `RegistrationBase && !base.contains `RegistrationImport do
    throwError "unexpected direct imports"
  for (claim,p,rule,prior,now,manual,installed,via) in [
      (``ReadA,``Pair.histBind,``Observers.loadA,``Before.readA,``After.readA,
        ``manualA,``installedA,``After.viaA),
      (``ReadB,``Pair.histLayout,``movedRead,``Before.readB,``After.readB,
        ``manualB,``installedB,``After.viaB)] do
    for n in [prior,now,via] do
      unless (← getConstInfo n).type.isConstOf claim do throwError "different VC at {n}"
    let target := mkApp (mkConst rule) (mkConst p)
    applied now claim (← proofOf now) target
    for (consumer,provider) in [(prior,manual),(via,installed)] do
      applied consumer claim (← proofOf consumer)
        (mkApp2 (mkConst ``Solver.solve) (mkConst claim) (mkConst provider))
      let body ← proofOf provider
      unless body.isAppOfArity ``Solver.mk 2 && body.appFn!.appArg!.isConstOf claim do
        throwError "unexpected solver {provider}"
      applied provider claim body.appArg! target
  let blocked := [``accumulator,``owner,``shiftedRule,``installA,``installB]
  checkPass env [``siteA,``After.observeA] (blocked ++ [``movedRead,``manualA,``installedA])
    [``chosenA,``Observers.Selected.atReturn,``Observers.Selected.observe,
      ``getBind,``Pair.histBind,``After.readA,``Observers.loadA]
  checkPass env [``siteB,``After.observeB] (blocked ++ [``Observers.loadA,``manualB,``installedB])
    [``chosenB,``Observers.Selected.atReturn,``Observers.Selected.observe,
      ``getLayout,``Pair.histLayout,``After.readB,``movedRead]

#print axioms before
#print axioms after
#print axioms current
#print axioms reject
#print axioms staleRules
#print axioms staleInstances
#print axioms reordered
end History.Registration
