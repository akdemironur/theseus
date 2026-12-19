import Theseus.Framework.Obligations

namespace Theseus.Framework.VC
open Lean Meta Elab Tactic

register_option theseus.traceVC : Bool := {
  defValue := false
  descr := "report each verified rule and attempt at closing one generated condition"
}

private def combine (path suffix : String) :=
  if path.isEmpty then suffix else path ++ "." ++ suffix

private def kind (role fallback : String) (target : Lean.Expr) : String :=
  if role == "positive" || role == "negative" || role == "onTrue" || role == "onFalse" then "branch"
  else if target.isAppOf ``Activation.Cleaning then "cleanup"
  else if target.isAppOf ``Activation.Body || target.isAppOf ``Buffer.Runs then "body"
  else if target.isAppOf ``Buffer.Read then if fallback == "guard" || role == "guard" then "guard" else "read"
  else if target.isAppOf ``Preserves then "preservation"
  else if target.isAppOf ``Logic.Fits then "arithmetic"
  else match role with
    | "initiation" | "progress" | "cost" | "guard" | "body" | "exit" | "footprint"
    | "preservation" | "events" | "transition" | "exceptional" | "normal" | "cleanup" => role
    | "locals" | "part" | "kept" | "frame" | "restore" | "transfer" | "ready" | "index" => "footprint"
    | "room" | "budget" | "space" => "cost"
    | "nonnegative" | "safe" | "bound" | "eq" => "arithmetic"
    | "positive" | "negative" | "onTrue" | "onFalse" => "branch"
    | "post" | "result" => "exit"
    | _ => fallback

private def premise (parent name : Name) (n : Nat) : String :=
  let clean := name.eraseMacroScopes
  let root := parent.eraseMacroScopes
  let names := if root.isPrefixOf clean then clean.components.drop root.components.length else clean.components
  let parts := names.map (·.toStringWithSep "." false)
  (parts.find? (fun part => !part.contains ":")).getD ("p" ++ toString n)

private def applied (g : MVarId) (default : String) : MetaM String := do
  let some proof ← getExprMVarAssignment? g | return default
  let some name := proof.consumeMData.getAppFn.constName? | return default
  return name.toString

private def instrument (label : String) (roles : List String) (action : TacticM Unit)
    (atSite : Option Lean.Expr := none) : TacticM Unit := focus do
  withMainContext do
    let g ← getMainGoal
    let old ← g.getTag
    let goal := (← instantiateMVars (← g.getType)).cleanupAnnotations
    let c ← source (context old) goal
    let c ← match atSite with
      | none => pure c
      | some site => span site c
    let root := combine c.route label
    action
    let rule ← applied g label
    let parts ← getUnsolvedGoals
    if !roles.isEmpty && parts.length != roles.length then
      throwError "unexpected number of conditions for {rule}"
    let mut used := #[]
    for h in parts, i in [:parts.length] do
      let role := roles[i]?.getD (premise old (← h.getTag) i)
      let role := if label == "pure" && role == "p0" && rule.endsWith "getElem?_eq_getElem"
        then "bound" else role
      let role := if used.contains role then role ++ toString i else role
      used := used.push role
      let target := (← instantiateMVars (← h.getType)).cleanupAnnotations
      let label ← match_expr goal with
        | Activation.Cleaning _ _ _ pending _ _ _ _ _ => do
          if role == "post" then
            pure (if (← whnf pending).isAppOf ``Activation.Pending.throws then "exceptional" else "normal")
          else pure (kind role c.kind target)
        | _ => pure (kind role c.kind target)
      let rule := if rule == "id" || rule == "pure" then c.rule else rule
      let next := {c with route := combine root role, kind := label, rule}
      h.setTag (next.tag role)
    if theseus.traceVC.get (← getOptions) then
      let row := Json.mkObj [("id",toJson root),("rule",toJson rule),
        ("class",toJson c.kind),("closed",toJson parts.isEmpty),("generated",toJson parts.length)]
      logInfo m!"{row.compress}"

elab "cpp_vc_loop " pos:term:arg " using " ann:term:arg start:term:arg : tactic => do
  instrument "loop" ["initiation","locals","cost","footprint","guard","body","exit"] do
    evalTactic (← `(tactic| (apply loop $pos $ann $start; case anchor => rfl)))

elab "cpp_vc_next " witness:term:arg : tactic => do
  instrument "next" ["preservation","progress","locals","cost","footprint"] do
    evalTactic (← `(tactic| apply advance $witness))

elab "cpp_vc_if " cond:term:arg : tactic => do
  instrument "branch" ["guard","positive","negative"] do
    evalTactic (← `(tactic| apply Buffer.Runs.branch $cond))

elab "cpp_vc_store" : tactic => withMainContext do
  let_expr Effects.statement _ _ S _ pos := ← instantiateMVars (← getMainTarget)
    | throwError "expected Effects.statement at a selected assignment"
  let summary ← Term.exprToSyntax S
  let site ← mkAppM ``Position.statement #[pos]
  instrument "store" [] (do
    evalTactic (← `(tactic|
      (intro γ state mem pre budget
       apply Effects.store $summary
       case' lookup => try exact Designates.localVar pre
       case' read => try exact evalIndex rfl
       case' after => intro block slot)))) (some site)

elab "cpp_vc_effect " witness:term:arg : tactic => withMainContext do
  let_expr Iris.BI.BIBase.Entails _ _ _ post := ← instantiateMVars (← getMainTarget)
    | throwError "expected an effect postcondition"
  let_expr Effects.post _ _ _ _ _ e _ _ := post.headBeta
    | throwError "expected Effects.post after settling the checked path"
  let result := if (← whnf e).isAppOf ``Logic.Exit.raised then "exceptional" else "normal"
  instrument "effects" ["restore","transition",result,"footprint","events","budget","cost"] do
    evalTactic (← `(tactic| apply Effects.finish $witness))

syntax "cpp_vc_step" (" [" term,* "]")? : tactic
elab_rules : tactic
| `(tactic| cpp_vc_step $[[$rules,*]]?) => withMainContext do
  let goal := (← instantiateMVars (← getMainTarget)).cleanupAnnotations
  if goal.isAppOf ``Buffer.Runs || goal.isAppOf ``Buffer.Read then
    instrument "range" [] do
      evalTactic (← `(tactic| first | cpp_range_command | cpp_range_read_step))
  else if goal.isAppOf ``Activation.Body || goal.isAppOf ``Activation.Cleaning then
    instrument (if goal.isAppOf ``Activation.Body then "scope" else "cleanup") [] do
      evalTactic (← `(tactic| cpp_scope_step $[[$rules,*]]?))
  else if goal.isAppOf ``Iris.BI.BIBase.Entails then
    let c := context (← (← getMainGoal).getTag)
    unless c.kind == "normal" || c.kind == "exceptional" do throwError "expected a cleanup postcondition"
    instrument "post" [] do evalTactic (← `(tactic| cpp_scope_post))
  else if goal.isAppOf ``Logic.Source.Body || goal.isAppOf ``WriteBody || goal.isAppOf ``WriteReturn then
    instrument "statement" [] do evalTactic (← `(tactic| cpp_step))
  else
    let c := context (← (← getMainGoal).getTag)
    if c.kind == "normal" || c.kind == "exceptional" then
      throwError "inspect the exit property with cpp_report"
    instrument "pure" [] do evalTactic (← `(tactic| first | cpp_range_read_step | cpp_range_pure))

syntax "cpp_vc_run" (" [" term,* "]")? : tactic
macro_rules
| `(tactic| cpp_vc_run $[[$rules,*]]?) => `(tactic| repeat' cpp_vc_step $[[$rules,*]]?)


/-- One attempt per pending condition. Failed attempts are rolled back,
including assignments to shared metavariables and any solver messages. -/
elab "cpp_vc_auto" : tactic => do
  let pending ← getUnsolvedGoals
  let mut rest := []
  for g in pending do
    if ← g.isAssigned then continue
    let c := context (← g.getTag)
    let saved ← saveState
    let closed ← try
      let proof ← `(tactic| solve
        | assumption
        | rfl
        | exact Nat.le_refl _
        | (dsimp only [Buffer.Loop.valid,Buffer.Loop.rank,Buffer.Loop.data,
            Buffer.Loop.slots,Buffer.Loop.locals]; omega)
        | (rw [show ∀ k : Nat, (↑(k+1 : Nat):Int)-1 = k by intro k; omega]; rfl)
        | cpp_range_pure)
      let remaining ← withoutRecover <| evalTacticAt proof g
      pure remaining.isEmpty
    catch _ => pure false
    unless closed do
      saved.restore
      rest := g :: rest
    if theseus.traceVC.get (← getOptions) then
      let row := Json.mkObj [("attempt",toJson c.route),("class",toJson c.kind),
        ("rule",toJson c.rule),("closed",toJson closed)]
      logInfo m!"{row.compress}"
  setGoals rest.reverse

end Theseus.Framework.VC
