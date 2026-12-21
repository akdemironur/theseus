import Theseus.Framework.DiscoverObserve
import Theseus.Framework.DiscoverQuery
import Lean.Elab.ConfigEval.Instances

/-! Contract-only entry. All proposed annotations are replayed using
    the selected function, the original postcondition and the call rule.
    No implication filter or exploration procedure is a proof premise. -/
namespace Theseus.Framework.Buffer.Discovery
open Mutable.Flow Lean Meta Elab Command ConfigEval.EvalExpr

private def fields (v : Lean.Expr) (name : Name) (arity : Nat) : MetaM (Array Lean.Expr) := do
  let v ← whnf v
  unless v.isAppOfArity name arity do throwError "expected {name} in loop proposal"
  return v.getAppArgs

private def pair {α β : Type} (a : Lean.Expr → MetaM α) (b : Lean.Expr → MetaM β)
    (e : Lean.Expr) : MetaM (α × β) := do
  let vs ← fields e ``Prod.mk 4
  return (← a vs[2]!, ← b vs[3]!)

private partial def readVal (e : Lean.Expr) : MetaM Val := do
  let v ← whnf e
  if v.isAppOfArity ``Val.var 1 then return .var (← evalStringExpr v.appArg!)
  if v.isAppOfArity ``Val.lit 1 then return .lit (← evalIntExpr v.appArg!)
  if v.isAppOfArity ``Val.read 2 then
    return .read (← evalNatExpr v.appFn!.appArg!) (← readVal v.appArg!)
  let xs ← fields v ``Val.op 3
  return .op (← evalStringExpr xs[0]!) (← readVal xs[1]!) (← readVal xs[2]!)

private def readStore (e : Lean.Expr) := evalListExpr (pair evalStringExpr readVal) e
private def readTests (e : Lean.Expr) := evalListExpr (pair readVal evalBoolExpr) e

private def readPath (e : Lean.Expr) : MetaM Mutable.Flow.Path := do
  let a ← fields e ``Mutable.Flow.Path.mk 3
  return ⟨← readTests a[0]!, ← readStore a[1]!, ← evalListExpr (pair readVal readVal) a[2]!⟩

private def analyze (d : Ident) : CommandElabM Mutable.Flow.Plan := liftTermElabM do
  let q ← Term.elabTermAndSynthesize (← `(discover (Definition.fn $d))) none
  withTransparency .all do
    let e ← whnf (← instantiateMVars q)
    if e.isAppOf ``Except.error then
      throwError "discovery analysis failed: {← evalStringExpr e.appArg!}"
    unless e.isAppOf ``Except.ok do throwError "expected a concrete mutable definition"
    let a ← fields e.appArg! ``Mutable.Flow.Plan.mk 9
    return ⟨← evalListExpr evalStringExpr a[0]!, ← evalStringExpr a[1]!,
      ← evalStringExpr a[2]!, ← evalOptionExpr evalStringExpr a[3]!, ← readStore a[4]!,
      ← readVal a[5]!, ← evalListExpr readPath a[6]!, ← evalNatExpr a[7]!,
      ← evalOptionExpr readVal a[8]!⟩

initialize registerTraceClass `Theseus.discovery.emit

private partial def atSource (info : SourceInfo) : Syntax → Syntax
  | .node _ kind args => .node info kind (args.map (atSource info))
  | other => other.setInfo info

/-- All generated identifiers are fixed or positional. Source IDs and
    user input are never spliced as strings into the tactic script. -/
private def emit (s : String) : CommandElabM Unit := do
  trace[Theseus.discovery.emit] "{s}"
  match Parser.runParserCategory (← getEnv) `command s with
  | .ok cmd => elabCommand (atSource (SourceInfo.fromRef (← getRef)) cmd)
  | .error msg => throwError "loop proof construction failed: {msg}\n{s}"

private def requirePlan {α : Type} (r : Except String α) : CommandElabM α := do
  match r with
  | .ok v => return v
  | .error msg => throwError "discovery stopped: {msg}"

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
    (choices : List (List String)) : CommandElabM Unit := do
  let choices := choices.eraseDups.take 4
  if choices.isEmpty then throwError "no candidate survived"
  for (extra,i) in choices.zipIdx do
    let id := i+1
    let kind := if extra.any (·.startsWith "result ") then "observation" else "state"
    let fields := if kind == "observation" then "result" :: points else points
    report #[s!"replay {id}/{choices.length} {kind} {extra}"]
    let saved ← get
    let start ← IO.monoMsNow
    let ticks ← IO.getNumHeartbeats
    let attempt := do
      emit (← requirePlan (s.render plan extra))
      emit (← requirePlan (s.proof fields))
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
  let selected := mkIdent `selected
  let layout := mkIdent `layout
  let allowed := mkIdent `allowed
  let writes := mkIdent `writes
  let result := mkIdent `result
  let spec := mkIdent `spec
  elabCommand (← `(def $selected := cpp_select% (definition $prog $key)))
  let p ← analyze selected
  let args := p.params.map fun id =>
    if id == p.ptr then ".ptr a" else if id == p.len then ".int n" else ".int x"
  elabCommand (← `(def $allowed : List Int → Int → Prop := $pre))
  elabCommand (← `(def $writes : List Int → Int → Nat → Prop := $frame))
  elabCommand (← `(def $result : Mutable.Post := $post))
  let ns ← getCurrNamespace
  let properties ← liftTermElabM do extractPost (ns ++ `result)
  let projected ← points "point" properties
  let returned ← points "atResult" (← liftTermElabM do extractReturned (ns ++ `result))
  let obs ← liftTermElabM do cut? (ns ++ `result)
  if let some value := obs then
    liftTermElabM do
      let name := ns ++ `observation
      let type ← inferType value
      addDecl (.defnDecl { name, levelParams := [], type, value, hints := .regular 1, safety := .safe })
      enableRealizationsForConst name
  let s := { (Space.ofPlan p).classify with observed := obs.isSome }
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
  emit ("def layout : Scalar.Layout Int := Scalar.layoutOf selected fun a n x => [" ++
    String.intercalate ", " args ++ "]")
  let n := Syntax.mkNumLit (toString p.slots)
  elabCommand (← `(abbrev $spec := Mutable.Contract $prog $key $layout $allowed $n
    (fun xs k a v => Mutable.outside $writes xs k a ∧ $result xs k a v)))
  let regions ← requirePlan (s.proposeRegions domain proposal projected)
  let base := if query.permutation then ["s.1.Perm xs"] else []
  let mut choices := regions.map (base ++ ·)
  let mut fields := projected ++ returned
  if query.result.isEmpty && p.paths.all (·.writes.isEmpty) then
    let observations ← requirePlan (s.observations domain proposal)
    choices := observations.map (fun o => [o]) ++ choices
  else if query.result.isEmpty && p.ret.isSome then
    let reductions ← points "reduction" (← liftTermElabM do extractReduction (ns ++ `result))
    if let some name := reductions.head? then
      let slices ← requirePlan (s.observations domain proposal (some name))
      fields := fields ++ reductions
      choices := (choices.flatMap fun extra => slices.map (· :: extra)) ++ choices
  let shifted ← points "boundary" (← liftTermElabM do shiftedResults properties)
  if !shifted.isEmpty then
    let terms ← requirePlan (s.boundaryFacts domain proposal shifted)
    fields := fields ++ shifted
    choices := (choices.flatMap fun extra => terms.map (· :: extra)) ++ choices
  let cuts ← requirePlan (s.resultRegions domain returned)
  let conditions ← requirePlan (s.implications domain proposal)
  let combos := choices.flatMap fun extra => cuts.map (extra ++ ·)
  let plans := if conditions.isEmpty then combos else
    -- Retain a trial without conditional facts even at the proposal limit.
    (combos.take 3).map (conditions ++ ·) ++ combos
  replay s proposal fields plans

end Theseus.Framework.Buffer.Discovery
