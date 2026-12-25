import Theseus.Framework.DiscoverObserve
import Theseus.Framework.DiscoverRender
import Theseus.Framework.DiscoverLoop
import Theseus.Framework.DiscoverOps
import Theseus.Framework.DiscoverPost
import Lean.Elab.ConfigEval.Instances

/-! Contract-only entry. All proposed annotations are replayed using
    the selected function, the original postcondition and the call rule.
    No implication filter or exploration procedure is a proof premise. -/
namespace Theseus.Framework.Buffer.Discovery
open Mutable.Flow Lean Meta Elab Command ConfigEval.EvalExpr

initialize registerTraceClass `Theseus.discovery.emit

private def emit (s : String) : CommandElabM Unit := do
  trace[Theseus.discovery.emit] "{s}"
  LoopSyntax.emitCommand "loop" s

initialize registerTraceClass `Theseus.discovery.search
initialize registerTraceClass `Theseus.discovery.time

private def meter (stage : String) (start elapsed : Nat) : CommandElabM Unit := do
  let now ← IO.monoMsNow
  let ticks ← IO.getNumHeartbeats
  trace[Theseus.discovery.time] "{stage} {now-start} ms {(ticks-elapsed)/1000} heartbeats"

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

private def report (log : Array String) : CommandElabM Unit := do
  trace[Theseus.discovery.search] "{String.intercalate "\n" log.toList}"

/-- Elaborate alternatives in order. Keep only a complete elaboration.
    A discarded command leaves no theorem, instance or environment extension.
    The last failure is reported with its full context. -/
private def replay (s : Space) (plan : Proposal) (points : List String)
    (choices : List (List Fact)) : CommandElabM Unit := do
  if choices.isEmpty then throwError "no candidate survived"
  for (choice,i) in choices.zipIdx do
    let extra := choice.map Fact.text
    let id := i+1
    let observed := choice.any Fact.observation
    let kind := if observed then "observation" else "state"
    let fields := if observed then "result" :: points else points
    report #[s!"replay {id}/{choices.length} {kind} {extra}"]
    let saved ← get
    let start ← IO.monoMsNow
    let ticks ← IO.getNumHeartbeats
    let attempt := do
      emit (← LoopSyntax.requirePlan "discovery" (s.render plan extra))
      emit (← LoopSyntax.requirePlan "discovery" (s.proof fields))
      meter s!"replay {id}" start ticks
    if id == choices.length then
      withScope (fun sc => {sc with opts := Elab.async.set sc.opts false}) attempt
      return
    let mut why := ""
    try
      withScope (fun sc => {sc with opts := Elab.async.set sc.opts false}) attempt
      let log := (← get).messages
      if !log.hasErrors && (← getEnv).contains ((← getCurrNamespace) ++ `correct) then return
      if let some m := log.toList.find? (·.severity == .error) then why ← m.toString
    catch err =>
      why ← err.toMessageData.toString
    set saved
    meter s!"rejected {id}" start ticks
    report #[s!"rejected {id} {why}"]

elab "cpp_discover " prog:ident key:str " requires " pre:term:arg
    " modifies " frame:term:arg " ensures " post:term:arg : command => do
  let start ← IO.monoMsNow
  let ticks ← IO.getNumHeartbeats
  let p ← Mutable.Flow.inputs "discovery" prog key pre frame post
  let ns ← getCurrNamespace
  let properties ← liftTermElabM do extractPost (ns ++ `result)
  let projected ← points "point" properties
  let returned ← points "atResult" (← liftTermElabM do extractReturned (ns ++ `result))
  let observed ← liftTermElabM do declareCut ns
  let s := { (Space.ofPlan p).classify with observed }
  let query ← liftTermElabM do readQuery s (ns ++ `allowed) (ns ++ `result)
  let domain := query.domain
  meter "projection" start ticks
  let beginSearch ← IO.monoMsNow
  let searchTicks ← IO.getNumHeartbeats
  let proposal ← match suggest s domain query.result with
    | .ok v => report v.log *> pure v
    | .error notes => do
      meter "no proposal" beginSearch searchTicks
      report notes
      throwError "discovery failed: {notes.back!}"
  meter "inference" beginSearch searchTicks
  Mutable.Flow.contract emit p prog key
  let reductions ← if p.ret.isSome then
      points "reduction" (← liftTermElabM do extractReduction (ns ++ `result) (some s))
    else pure []
  let shifted ← points "boundary" (← liftTermElabM do shiftedResults properties)
  let choices ← LoopSyntax.requirePlan "discovery"
    (s.candidates query proposal projected returned reductions shifted)
  replay s proposal (projected ++ returned ++ reductions ++ shifted) choices

end Theseus.Framework.Buffer.Discovery
