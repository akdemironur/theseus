import RegionProject
import RegionTransfer
import RegionSlices
import RegionNormalize

/-! Contract-only inference with single-cell propagation. Reuse the
    existing affine solver, mutable renderer, call rule and proof tactics. -/
namespace Theseus.Framework.Buffer.Discovery.Region
open Lean Meta Elab Command

/-- All generated identifiers are fixed or positional. Source IDs and
    user input are never spliced as strings into the tactic script. -/
private def emit (s : String) : CommandElabM Unit := do
  trace[Theseus.discovery.emit] "{s}"
  match Parser.runParserCategory (← getEnv) `command s with
  | .ok cmd => elabCommand (Mutable.Flow.atSource (SourceInfo.fromRef (← getRef)) cmd)
  | .error msg => throwError "loop proof construction failed: {msg}\n{s}"

private def requirePlan {α : Type} (r : Except String α) : CommandElabM α := do
  match r with
  | .ok v => return v
  | .error msg => throwError "discovery stopped: {msg}"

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
  let script ← requirePlan (s.proof fields)
  for (extra,i) in plans.zipIdx do
    trace[Theseus.discovery.search] "region replay {i+1}/{plans.length} {extra}"
    let attempt := withScope (fun sc => {sc with opts := Elab.async.set sc.opts false}) do
      emit (← requirePlan (s.render p extra))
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
  let selected := mkIdent `selected
  let layout := mkIdent `layout
  let allowed := mkIdent `allowed
  let writes := mkIdent `writes
  let result := mkIdent `result
  let spec := mkIdent `spec
  elabCommand (← `(def $selected := cpp_select% (definition $prog $key)))
  let p ← Mutable.Flow.analyzePlan "region discovery" selected
  let args := p.params.map fun id =>
    if id == p.ptr then ".ptr a" else if id == p.len then ".int n" else ".int x"
  elabCommand (← `(def $allowed : List Int → Int → Prop := $pre))
  elabCommand (← `(def $writes : List Int → Int → Nat → Prop := $frame))
  elabCommand (← `(def $result : Mutable.Post := $post))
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
  emit ("def layout : Scalar.Layout Int := Scalar.layoutOf selected fun a n x => [" ++
    String.intercalate ", " args ++ "]")
  let n := Syntax.mkNumLit (toString p.slots)
  elabCommand (← `(abbrev $spec := Mutable.Contract $prog $key $layout $allowed $n
    (fun xs k a v => Mutable.outside $writes xs k a ∧ $result xs k a v)))
  let graph ← requirePlan (learn s domain proposal)
  trace[Theseus.discovery.search] "{String.intercalate "\n" graph.log.toList}"
  let base := if pr.perm then ["s.1.Perm xs"] else []
  let regions ← requirePlan (s.proposeRegions domain proposal pts)
  let equations ← requirePlan (slices s domain proposal parts)
  let guarded ← requirePlan (witnesses s domain proposal atRet)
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
      let terms ← requirePlan (s.observations domain proposal (some f))
      fields := fields ++ projected
      isolated := choices.flatMap fun rest => terms.map (· :: rest)
  replay s proposal fields (replayOrder [isolated, choices])

end Theseus.Framework.Buffer.Discovery.Region
