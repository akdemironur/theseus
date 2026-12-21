import Theseus.Framework.InvokePlan
import Theseus.Framework.InvokeCell
import Theseus.Framework.InvokeStore
import Theseus.Framework.Inspect
import Theseus.Library.Execution
import Theseus.Logic.Normal

/-! Opt-in generation of public client, library, link, adequacy and
independent execution declarations. Declaration names, input keys and
numeric answers are never used to look up a solution. -/
namespace Theseus.Framework.Invoke
open Lean Meta Elab Tactic Logic

/-- Export is an extra rendering of the actual command syntax. This
flag affects only the log. The offline driver re-elaborates the text
in a separate process before accepting the export. -/
def emit (cmd : Syntax) : Command.CommandElabM Unit := do
  if (← IO.getEnv "THESEUS_INVOKE_EXPORT") == some "1" then
    let visible := cmd.rewriteBottomUp fun
      | .ident info raw val pre => .ident info raw val.eraseMacroScopes pre
      | stx => stx
    let source ← Command.liftCoreM (PrettyPrinter.ppCommand ⟨visible⟩)
    let row := Json.mkObj [("schema",toJson "theseus.invoke-source/1"),
      ("source",toJson (source.pretty 107))]
    logInfo m!"{row.compress}"
  Command.elabCommand cmd

private def expose (remaining : Nat) : TacticM Lean.Expr := do
  let t := (← instantiateMVars (← getMainTarget)).headBeta
  if t.isAppOf ``RefSpec || t.isAppOf ``Buffer.Contract || t.isAppOf ``Indexed.Invocation ||
      t.isAppOf ``Indexed.Method then return t
  let depth+1 := remaining | throwError "invocation specification exceeds the binder limit"
  if t.isForall then
    evalTactic (← `(tactic| intro))
  else if let some u ← unfoldDefinition? t then
    replaceMainGoal [← (← getMainGoal).change u]
  else throwError "unsupported invocation judgment {t}"
  withMainContext do expose depth

syntax "cpp_invoke_body " term:arg " using " term:arg " with " term:arg : tactic
elab_rules : tactic
| `(tactic| cpp_invoke_body $d:term using $link:term with $config:term) => do
  let goal ← expose 32
  withMainContext do
    let base ← Term.elabTerm d none
    let binding ← mkAppM ``Definition.link #[base,← Term.elabTerm link none]
    let name ← mkAppM ``Definition.key #[binding]
    let key ← match_expr goal with
      | RefSpec _ key _ _ _ => mkAppM ``refName #[key]
      | Buffer.Contract _ key _ _ _ => pure key
      | Indexed.Invocation _ _ key _ _ _ _ _ _ => pure key
      | Indexed.Method _ _ key _ _ _ _ _ _ _ _ _ _ => pure key
      | _ => throwUnsupportedSyntax
    unless ← isDefEq name key do throwError "selection mismatch, expected {key}, found {name}"
    if goal.isAppOf ``Indexed.Invocation then
      return ← evalTactic (← `(tactic| cpp_field_change $config using $link))
    if goal.isAppOf ``Indexed.Method then
      let mut xs := #[]
      let use ← Term.elabTerm link none
      let mut contributes := false
      for localDecl in ← getLCtx do
        if localDecl.toExpr == use then contributes := true
        if !contributes || localDecl.isImplementationDetail || (← isProp localDecl.type) then continue
        xs := xs.push localDecl.toExpr
      let laws ← Term.exprToSyntax (← mkAppM' (← Term.elabTerm config none) xs)
      let chosen ← Term.exprToSyntax binding
      return ← evalTactic (← `(tactic| cpp_guard_store $laws on $chosen))
    let shape ← mkAppM ``Option #[mkConst ``Countdown]
    let config ← whnf (← Term.elabTerm config (some shape))
    let plan := if config.isAppOf ``Option.some then some config.appArg! else none
    if goal.isAppOf ``Buffer.Contract then
      let some plan := plan | throwError "missing loop invariant"
      let plan ← Term.exprToSyntax plan
      let chosen ← Term.exprToSyntax binding
      evalTactic (← `(tactic| cpp_countdown $chosen using $plan))
    else
      if plan.isSome then throwError "unused invariant"
      evalTactic (← `(tactic| cpp_verify using $link))

/-- A case creates separately named theorems. The public proof is
elaborated before the provider. Its context contains only the contract
as a local assumption. Each premise is closed by the existing rules,
with the supplied budget confined to the execution witness. -/
syntax "cpp_invoke " ident " (" term ", " term ", " term ", " num ", " term ")" " : "
  term " => " term (" under " term)? : command

open Command in
elab_rules : command
| `(cpp_invoke $name:ident ($h:term, $p:term, $key:term, $fuel:num, $config:term) :
      $spec:term => $answer:term $[under $api:term]?) => do
  let label (part : Name) := mkIdentFrom name (name.getId ++ part)
  let selected := label `selected
  let caller := label `caller
  let body := label `body
  let linked := label `linked
  let lookup := label `lookup
  let verified := label `verified
  let safe := label `safe
  let witness := label `witness
  let outcome := label `outcome
  let ns ← getCurrNamespace
  let required (id : Ident) (cmd : Syntax) : CommandElabM Unit := do
    emit cmd
    let key := ns ++ id.getId
    let some decl := (← getEnv).checked.get.find? key
      | throwError "invocation did not export {key}"
    let some value := decl.value? (allowOpaque := true)
      | throwError "invocation produced an unproved declaration {key}"
    if decl.type.hasSorry || value.hasSorry || value.hasMVar then
      throwError "invocation stopped at {key}, unresolved obligation"
  if let some iface := api then
    required caller (← `(theorem $caller:ident {V} (contract : $iface $p V) :
        VerifiedMain $p (· = $answer) (fun _ => False) := by cpp_client))
  else
    required caller (← `(theorem $caller:ident (contract : $spec $p) :
        VerifiedMain $p (· = $answer) (fun _ => False) := by cpp_client))
  required selected (← `(def $selected:ident := cpp_select% (definition $h $key)))
  required body (← `(theorem $body:ident {q : Program} (matchH : Header.Linked $h q) : $spec q := by
      cpp_invoke_body $selected using matchH with $config:term))
  required linked (← `(theorem $linked:ident : Header.Linked $h $p := by
      constructor <;> first | rfl | decide +kernel))
  required lookup (← `(theorem $lookup:ident :
      (Program.funcs $p).find? (·.name == $key) = some (Definition.fn $selected) :=
      Header.Linked.function $linked (Definition.found $selected)))
  required witness (← `(theorem $witness:ident : OutcomeOf $p (.normal $answer) :=
      Library.Execution.witness $fuel (by decide +kernel)))
  unless api.isSome do
    required verified (← `(theorem $verified:ident : VerifiedMain $p (· = $answer) (fun _ => False) :=
        $caller ($body $linked)))
    required safe (← `(theorem $safe:ident : NormalResult $p $answer := VerifiedMain.normal $verified))
    required outcome (← `(theorem $outcome:ident (o : Outcome) : OutcomeOf $p o ↔ o = .normal $answer :=
        ⟨VerifiedMain.only $verified, fun eq => eq.symm ▸ $witness⟩))
  let roots := [caller,selected,body,linked,lookup,witness] ++
    if api.isSome then [] else [verified,safe,outcome]
  let row := Json.mkObj [("schema",toJson "theseus.invoke/1"),("root",toJson (ns ++ name.getId).toString),
    ("fuel",toJson fuel.getNat),("proof",toJson "checked"),("replay",toJson "leanchecker -v"),
    ("install",toJson (if api.isSome then "required" else "closed")),
    ("declarations",toJson (roots.map
      (fun n => (ns ++ n.getId).toString)))]
  logInfo m!"{row.compress}"

end Theseus.Framework.Invoke
