import StrongRender

/-! The command accepts an ordinary scalar result. Only the search sees
    its relational projection. The theorem uses the original result and
    the existing scalar contract on every continuation. -/
namespace Theseus.Framework.Buffer.Discovery.Strong
open Lean Meta Elab Command

private def emit (s : String) : CommandElabM Unit := do
  trace[Theseus.discovery.emit] "{s}"
  let sourceText := "open Theseus Framework Framework.Buffer Framework.Buffer.Mutable Logic in\n" ++ s
  match Parser.runParserCategory (← getEnv) `command sourceText with
  | .ok cmd => elabCommand (Mutable.Flow.atSource (SourceInfo.fromRef (← getRef)) cmd)
  | .error msg => throwError "scalar proof construction failed: {msg}\n{s}"

private def requirePlan {α : Type} (r : Except String α) : CommandElabM α := do
  match r with
  | .ok v => return v
  | .error msg => throwError "scalar discovery stopped: {msg}"

private def define (name : Name) (value : Lean.Expr) : TermElabM Unit := do
  let type ← inferType value
  addDecl (.defnDecl { name, levelParams := [], type, value, hints := .regular 1, safety := .safe })
  enableRealizationsForConst name

private def project (ns : Name) : TermElabM Bool := do
  let .defnInfo f ← getConstInfo (ns ++ `answer) | throwError "missing scalar answer"
  let post ← forallTelescopeReducing (mkConst ``Mutable.Post) fun args _ => do
    let #[xs,k,a,v] := args | throwError "expected a four-argument array post"
    let value ← mkAppM ``Value.num #[f.value.beta #[xs,k]]
    mkLambdaFVars args (mkAnd (← mkEq a xs) (← mkEq v value))
  define (ns ++ `result) post
  let some expr ← cut? (ns ++ `result) | return false
  define (ns ++ `observation) expr
  return true

private def replay (s : Space) (plan : Proposal) (choices : List (List String)) :
    CommandElabM Unit := do
  let choices := choices.eraseDups.take 4
  if choices.isEmpty then throwError "no scalar candidate survived"
  let script ← requirePlan s.scalarProof
  for (extra,i) in choices.zipIdx do
    trace[Theseus.discovery.search] "scalar replay {i+1}/{choices.length} {extra}"
    let attempt := withScope (fun sc => {sc with opts := Elab.async.set sc.opts false}) do
      emit (← requirePlan (s.render plan extra))
      emit script
    if i+1 == choices.length then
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
    trace[Theseus.discovery.search] "scalar rejected {i+1} {why}"

elab "cpp_discover_scalar " prog:ident key:str " requires " pre:term:arg
    " ensures " post:term:arg : command => do
  let selected := mkIdent `selected
  let allowed := mkIdent `allowed
  let answer := mkIdent `answer
  let writes := mkIdent `writes
  let layout := mkIdent `layout
  let spec := mkIdent `spec
  elabCommand (← `(def $selected := cpp_select% (definition $prog $key)))
  let p ← Mutable.Flow.analyzePlan "scalar discovery" selected
  unless p.ret.isSome do throwError "expected an integer return"
  unless p.paths.all (·.writes.isEmpty) do throwError "array write in read-only body"
  elabCommand (← `(def $allowed : List Int → Int → Prop := $pre))
  elabCommand (← `(def $answer : List Int → Int → Int := $post))
  elabCommand (← `(def $writes : List Int → Int → Nat → Prop := fun _ _ _ => False))
  let ns ← getCurrNamespace
  let observed ← liftTermElabM do project ns
  let s := { (Space.ofPlan p).classify with observed }
  let query ← liftTermElabM do readQuery s (ns ++ `allowed) (ns ++ `result)
  let proposal ← match suggest s query.domain query.result with
    | .ok v => do
      trace[Theseus.discovery.search] "{String.intercalate "\n" v.log.toList}"
      pure v
    | .error notes => do
      trace[Theseus.discovery.search] "{String.intercalate "\n" notes.toList}"
      throwError "scalar discovery failed: {notes.back!}"
  let args := p.params.map fun id =>
    if id == p.ptr then ".ptr a" else if id == p.len then ".int n" else ".int x"
  emit ("def layout : Scalar.Layout Int := Scalar.layoutOf selected fun a n x => [" ++
    String.intercalate ", " args ++ "]")
  let n := Syntax.mkNumLit (toString p.slots)
  elabCommand (← `(abbrev $spec := Scalar.Contract $prog $key $layout $allowed (fun _ => $n) $answer))
  let mut choices := [[]]
  if query.result.isEmpty then
    let observations ← requirePlan (s.observations query.domain proposal)
    choices := observations.map (fun o => [o]) ++ choices
  let facts ← requirePlan (s.implications query.domain proposal)
  let plans := if facts.isEmpty then choices else (choices.take 3).map (facts ++ ·) ++ choices
  replay s proposal plans

end Theseus.Framework.Buffer.Discovery.Strong
