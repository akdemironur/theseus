import StampLink
import StampWitness
import Lean

namespace Stamp
open Theseus Logic Framework

theorem exactResult (o : Outcome) : OutcomeOf original o ↔ o = .normal 42 :=
  ⟨verified.only, fun h => h.symm ▸ before⟩

theorem exactEdit (o : Outcome) : OutcomeOf changed o ↔ o = .normal 42 :=
  ⟨updated.only, fun h => h.symm ▸ afterEdit⟩

theorem wrong : ¬ VerifiedMain changed (· = 41) (fun _ => False) := by
  intro claim
  have := Outcome.normal.inj (claim.only afterEdit)
  omega

section
attribute [-instance] registered
example {p : Program} (entry : initial p = initial original) (api : API p) :
    VerifiedMain p (· = 42) (fun _ => False) := by
  fail_if_success (cpp_client; done)
  exact consume entry api
end

open Lean

/-- Follow types, opaque values and constructor declarations of each role. -/
private def audit (root : Name) (needed forbidden : List Name) : CoreM Unit := do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut todo := [root]
  while let c :: tail := todo do
    todo := tail
    if seen.contains c then continue
    seen := seen.insert c
    if forbidden.contains c then throwError "{root} depends on {c}"
    let some info := env.checked.get.find? c | throwError "missing {c}"
    if let .axiomInfo _ := info then
      unless [``propext,``Quot.sound,``Classical.choice].contains c do throwError "unexpected axiom {c}"
    todo := info.type.getUsedConstants.toList ++ todo
    if let some term := info.value? (allowOpaque := true) then
      todo := term.getUsedConstants.toList ++ todo
    if let .inductInfo ind := info then todo := ind.ctors ++ todo
  for c in needed do
    unless seen.contains c do throwError "{root} does not use {c}"

run_cmd Lean.Elab.Command.liftCoreM do
  let probes := [``before,``afterEdit,``Library.Execution.witness,``Theseus.run]
  audit ``consume [``registered,``Buffer.Caller.ClientPlan.call,``original]
    ([``install,``reinstall,``library,``revision,``model] ++ probes)
  audit ``install [``selected,``Buffer.implement,``model,``VC.advance] (``consume :: probes)
  audit ``reinstall [``edited,``Buffer.implement,``model] ([``consume,``install,``library] ++ probes)
  audit ``verified [``consume,``install,``linked] probes
  audit ``updated [``consume,``reinstall,``relinked,``sameEntry] (``install :: probes)
  audit ``safe [``verified,``adequacy] probes
  audit ``safeEdit [``updated,``adequacy] probes
  for c in [``before,``afterEdit] do
    audit c [``Library.Execution.witness,``Theseus.run] [``VerifiedMain,``install,``reinstall,``consume]
  logInfo "Checked the caller, providers, links, adequacy and witnesses."

#print axioms exactResult
#print axioms exactEdit
#print axioms wrong

end Stamp
