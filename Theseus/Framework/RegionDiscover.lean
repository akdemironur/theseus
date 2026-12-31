import Theseus.Framework.RegionProject
import Theseus.Framework.RegionTransfer
import Theseus.Framework.RegionSlices
import Theseus.Framework.RegionNormalize

/-! Contract-only inference with single-cell propagation. Reuse the
    existing affine solver, mutable renderer, call rule and proof tactics. -/
namespace Theseus.Framework.Buffer.Discovery.Region
open Lean Meta Elab Command

/-- All generated identifiers are fixed or positional. Source IDs and
    user input are never spliced as strings into the tactic script. -/
private def emit (s : String) : CommandElabM Unit := do
  trace[Theseus.discovery.emit] "{s}"
  LoopSyntax.emitCommand "loop" s

private def points (tag : String) (exprs : Array Lean.Expr) : CommandElabM (List String) := do
  let mut ids := []
  for (e,i) in exprs.zipIdx do
    let id := tag ++ toString i
    let name := (← getCurrNamespace) ++ Name.mkSimple id
    liftTermElabM do
      let type ← inferType e
      addDecl (.defnDecl { name, levelParams := [], type, value := e, hints := .regular 1, safety := .safe })
      enableRealizationsForConst name
    ids := id :: ids
  return ids.reverse

private def replay (s : Space) (p : Proposal) (fields : List String)
    (plans : List (List String)) : CommandElabM Unit := do
  if plans.isEmpty then throwError "no interval candidate survived"
  let script ← LoopSyntax.requirePlan "discovery" (s.proof fields)
  for (extra,i) in plans.zipIdx do
    trace[Theseus.discovery.search] "region replay {i+1}/{plans.length} {extra}"
    let attempt := withScope (fun sc => {sc with opts := Elab.async.set sc.opts false}) do
      emit (← LoopSyntax.requirePlan "discovery" (s.render p extra))
      emit ("open scoped Theseus.Framework.Buffer.Discovery.Region.Normalize in\n" ++ script)
    if i+1 == plans.length then
      attempt
      return
    let saved ← get
    let mut why := ""
    try
      attempt
      let log := (← get).messages
      if !log.hasErrors && (← getEnv).contains ((← getCurrNamespace) ++ `correct) then return
      if let some m := log.toList.find? (·.severity == .error) then why ← m.toString
    catch err =>
      why ← err.toMessageData.toString
    set saved
    trace[Theseus.discovery.search] "region rejected {i+1} {why}"

elab "cpp_discover_regions " prog:ident key:str " requires " pre:term:arg
    " modifies " frame:term:arg " ensures " post:term:arg : command => do
  let p ← Mutable.Flow.inputs "region discovery" prog key pre frame post
  let ns ← getCurrNamespace
  let post := ns ++ `result
  let pr ← liftTermElabM do project post
  let pts ← points "point" ((← liftTermElabM do extractPost post) ++ pr.point)
  let atRet ← points "atResult" (← liftTermElabM do extractReturned post)
  let parts ← points "relation" pr.slice
  let observed ← liftTermElabM do declareCut ns
  let s := { (Space.ofPlan p).classify with observed }
  let query ← liftTermElabM do readQuery s (ns ++ `allowed) post
  let domain := query.domain
  let proposal ← match suggest s domain query.result with
    | .ok v => do
      trace[Theseus.discovery.search] "{String.intercalate "\n" v.log.toList}"
      pure v
    | .error notes => do
      trace[Theseus.discovery.search] "{String.intercalate "\n" notes.toList}"
      throwError "region discovery failed: {notes.back!}"
  Mutable.Flow.contract emit p prog key
  let graph ← LoopSyntax.requirePlan "discovery" (learn s domain proposal)
  trace[Theseus.discovery.search] "{String.intercalate "\n" graph.log.toList}"
  let base := if pr.perm then ["s.1.Perm xs"] else []
  let regions ← LoopSyntax.requirePlan "discovery" (s.proposeRegions domain proposal pts)
  let equations ← LoopSyntax.requirePlan "discovery" (slices s domain proposal parts)
  let guarded ← LoopSyntax.requirePlan "discovery" (witnesses s domain proposal atRet)
  let fixed := regions.flatMap fun r => equations.map fun q => base ++ r ++ q
  let mut choices := []
  for facts in fixed do
    if !graph.assertions.isEmpty then choices := choices ++ [facts ++ graph.assertions]
    choices := choices ++ guarded.map (facts ++ ·)
  let mut fields := pts ++ atRet ++ parts
  let mut isolated := []
  if p.ret.isSome then
    let projected ← points "reduction" (← liftTermElabM do extractReduction post (some s))
    if let some f := projected.head? then
      let terms ← LoopSyntax.requirePlan "discovery" (s.observations domain proposal (some f))
      fields := fields ++ projected
      isolated := choices.flatMap fun rest => terms.map (· :: rest)
  replay s proposal fields (replayOrder [isolated, choices])

end Theseus.Framework.Buffer.Discovery.Region
