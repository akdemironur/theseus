import CutScope
namespace Theseus.Framework.Cut
open Logic Lean Meta Elab Tactic
open scoped CoreLife.Validator

elab "cpp_cut_enter " gathered:term:arg : tactic => withMainContext do
  let_expr Segment p s _ _ := ← instantiateMVars (← getMainTarget)
    | throwError "expected a semantic segment"
  let_expr State.live code _ _ := s | throwError "expected a live call"
  let_expr List.cons _ next _ := code | throwError "empty call context"
  let_expr Instr.invoke _ name _ := next | throwError "expected an invocation"
  let query ← mkAppM ``definition #[p,name]
  unless (← whnf query).isAppOf ``Except.ok do throwError "no definition for {name}"
  let d ← Term.exprToSyntax (← mkAppM ``checked #[query,← mkEqRefl (mkConst ``Bool.true)])
  evalTactic (← `(tactic| apply start $d $gathered rfl rfl rfl rfl rfl))

elab "cpp_cut_kind " label:ident : tactic => withMainContext do
  unless (← instantiateMVars (← getMainTarget)).isAppOf (``Body |>.getPrefix |>.append label.getId.eraseMacroScopes) do
    throwError "incorrect block phase"

elab "cpp_cut_scalar" : tactic => withMainContext do
  let_expr Cleaning _ _ _ xs _ _ _ := ← instantiateMVars (← getMainTarget)
    | throwError "no cleanup"
  let a ← Term.exprToSyntax (← mkAppM ``receiver #[xs])
  evalTactic (← `(tactic| apply Cleaning.scalar (a := $a)))

macro "cpp_cut_source" : tactic =>
  `(tactic| first
    | apply Body.statement Exec.skip
    | (apply Body.branch
       case test =>
         first
           | apply Source.Test.lt ⟨rfl,rfl,rfl⟩
           | apply Source.Test.gt ⟨rfl,rfl,rfl⟩
           | apply Source.Test.le ⟨rfl,rfl,rfl⟩
           | apply Source.Test.ge ⟨rfl,rfl,rfl⟩
         all_goals cpp_scope_read
       case' onTrue => intro path
       case' onFalse => intro path)
    | (apply Body.raise
       case read => cpp_scope_read
       case safe => first | assumption | lifetime_eq
       all_goals try lifetime_eq)
    | (apply Body.ret
       case read => cpp_scope_read
       case next => lifetime_eq))

macro "cpp_cut_cleanup" : tactic =>
  `(tactic| first
    | (cpp_cut_scalar
       case queue => lifetime_eq
       case valid => lifetime_eq
       case plain => lifetime_eq
       case leaf => lifetime_eq)
    | (apply Cleaning.done
       case queue => lifetime_eq
       case quiet => lifetime_eq))

macro "cpp_cut_call " spec:term:arg : tactic =>
  `(tactic| (
    apply Body.call (CallLocal.mk _ _ _ _) $spec
    case key => rfl
    case space => rfl
    case arg => exact Eval.var rfl
    case live => cpp_live_int
    case init => cpp_scope_eq))

macro "cpp_cut_destroy " spec:term:arg : tactic =>
  `(tactic| (
    apply Cleaning.explicit (w := []) $spec
    case queue => lifetime_eq
    case input => lifetime_eq))

macro "cpp_cut_body " gathered:term:arg " [" rules:term,* "]" : tactic =>
  `(tactic| focus
    cpp_cut_enter $gathered
    repeat' first
      | (cpp_cut_kind Body
         first
         | cpp_cut_source
         $[| apply Body.statement $rules]*
         $[| cpp_cut_call ($rules)]*)
      | (cpp_cut_kind Cleaning
         first
         | cpp_cut_cleanup
         $[| cpp_cut_destroy ($rules)]*))

end Theseus.Framework.Cut
