import HiddenTable
import Theseus.Framework.FiniteClient
import Theseus.Framework.PublicEntry

/-! Follow a public table through a reference client without computing a
    representation. State membership comes from initiality and closure.
    Resolution still follows the actual resumed statement at each call. -/
namespace Theseus.Framework.Finite.Hidden
open Logic Lean Meta Elab Tactic

private def nextCall : List Stmt → Option String
  | .seq [.decl _ (.call _ key [.var ..])] :: _ => some key
  | _ => none

/-- Normalize the public key before forming the closed ABI spelling.
    The original projection must check at this very same type. -/
private def applyCall (rule : Term) : TacticM Unit := withMainContext do
  let h ← Term.elabTerm rule none
  let ty₀ ← instantiateMVars (← inferType h)
  let_expr RefSpec _ name n z r := ty₀
    | throwError "expected a public operation, found {ty₀}, head {ty₀.getAppFn}"
  let key ← Term.exprToSyntax (← whnf name)
  let before ← Term.exprToSyntax (← reduce n)
  let after ← Term.exprToSyntax (← reduce z)
  let val ← Term.exprToSyntax (← reduce r)
  let stmt ← instantiateMVars (← getMainTarget)
  if stmt.isAppOf ``Source.Main then
    evalTactic (← `(tactic| refine Source.Main.call (name := $key)
      (n := $before) (z := $after) (r := $val) $rule rfl rfl
      ⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl ?_))
  else
    evalTactic (← `(tactic| refine Source.Resume.call (name := $key)
      (v := $before) (z := $after) (r := $val) $rule (by rfl) rfl rfl rfl
      ⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl rfl ?_))

private def matchesKey (key name : String) : Bool := key == refName name

private def action (m key : Lean.Expr) : MetaM Lean.Expr := do
  let mut acts ← mkAppM ``Model.actions #[m]
  for _ in [:64] do
    let_expr List.cons _ a rest := ← whnf acts
      | throwError "missing public operation for {key}"
    let name ← whnf (← mkAppM ``Model.name #[m,a])
    if (← whnf (← mkAppM ``matchesKey #[key,name])).isConstOf ``Bool.true then return a
    acts := rest
  throwError "finite action budget exhausted"

/-- Keep the resumed store and pointer small even with a symbolic coding.
    MVarId.change checks definitional equality with the actual continuation. -/
private def compact : TacticM Unit := withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  let_expr Source.Resume _ mem addr gen _ _ _ _ := goal
    | throwError "expected a continuation"
  let args := goal.getAppArgs
  let args := args.set! 1 (← reduce mem)
  let args := args.set! 2 (← reduce addr)
  let args := args.set! 3 (← reduce gen)
  let replacement := mkAppN goal.getAppFn args
  let g ← (← getMainGoal).change replacement
  replaceMainGoal [g]

private def commands (table : Term) : TacticM Unit := withMainContext do
  let h ← Term.elabTerm table none
  let_expr Interface _ _ m _ := ← inferType h
    | throwError "expected a public finite interface"
  applyCall (← `(Table.create $table))
  let finish ← whnf (← mkAppM ``Model.release #[m])
  let mut state ← mkAppM ``Model.initial #[m]
  let mut valid : Term ← `(Sound.initial (Table.sound $table))
  for _ in [:64] do
    compact
    let goal ← instantiateMVars (← getMainTarget)
    let_expr Source.Resume _ _ _ _ _ _ ss _ := goal
      | throwError "expected a resumed reference client"
    let_expr Option.some _ key := ← whnf (← mkAppM ``nextCall #[ss])
      | throwError "expected a public action or release"
    let s ← Term.exprToSyntax state
    if (← whnf (← mkAppM ``matchesKey #[key,finish])).isConstOf ``Bool.true then
      applyCall (← `(Table.release $table $s $valid))
      compact
      return
    let a ← action m key
    let op ← Term.exprToSyntax a
    let allowed ← `(by exact of_decide_eq_true rfl)
    applyCall (← `(Table.step $table $op $allowed $s $valid))
    valid ← `((Sound.total (Table.sound $table) $op $allowed $s $valid).1)
    let pair ← mkAppM ``Model.next #[m,a,state]
    state ← reduce (← mkAppM ``Prod.fst #[pair])
  throwError "finite client budget exhausted before release"

elab "cpp_hidden_commands " table:term : tactic => commands table

macro "cpp_hidden_client" " using " publicAPI:term : tactic =>
  `(tactic| (
    refine Hidden.use $publicAPI ?_
    intro states code table
    apply PublicEntry.begin
    case entry => assumption
    cpp_local cell
    cpp_hidden_commands table
    cpp_recover kept
    apply Source.Finish.ret
    case outer => exact outer rfl
    focus repeat' cpp_read_step
    all_goals first | rfl | (unfold Fits; decide +kernel)))

end Theseus.Framework.Finite.Hidden
