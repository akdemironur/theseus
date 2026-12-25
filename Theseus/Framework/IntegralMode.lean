import Theseus.Framework.IntegralRead
import Theseus.Framework.Reference

namespace Theseus.Framework.Integral
open Logic Lean Meta Elab Tactic

macro "cpp_cast_range" : tactic =>
  `(tactic| (
    try simp only [Width.image,Width.Safe,Width.result,Width.Representable,Width.modulus,Op.eval]
    try first | rfl | assumption | exact True.intro | cpp_range))

local syntax "cpp_numeric_op " term:arg term:arg : tactic
macro_rules
| `(tactic| cpp_numeric_op $ctx:term $op:term) =>
  `(tactic| first
    | apply Reader.binary $ctx $op .i32 rfl ⟨rfl,rfl,rfl⟩
    | apply Reader.binary $ctx $op .u32 rfl ⟨rfl,rfl,rfl⟩
    | apply Reader.binary $ctx $op .i64 rfl ⟨rfl,rfl,rfl⟩
    | apply Reader.binary $ctx $op .u64 rfl ⟨rfl,rfl,rfl⟩)

local syntax "cpp_numeric " term:arg : tactic
macro_rules
| `(tactic| cpp_numeric $ctx:term) =>
  `(tactic| (
    first
    | apply Reader.identity $ctx
    | apply Reader.truth $ctx
    | apply Reader.cast $ctx .i32 rfl
    | apply Reader.cast $ctx .u32 rfl
    | apply Reader.cast $ctx .i64 rfl
    | apply Reader.cast $ctx .u64 rfl
    | cpp_numeric_op $ctx .add
    | cpp_numeric_op $ctx .sub
    | cpp_numeric_op $ctx .mul
    | cpp_read_step
    | cpp_expression_step
    try case' converted => rfl
    try case' value => rfl))

@[tactic cppStep] private def stepIntegral : Tactic := fun _ => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  let view ← match_expr goal with
    | Source.Reads p env _ _ => mkAppM ``Reader.scalar #[p,env]
    | Read p env _ _ => mkAppM ``Reader.places #[p,env]
    | Reader.read _ d _ _ => pure d
    | _ =>
      unless [``Eq,``Width.Safe,``Width.Representable,``Fits].any goal.isAppOf do throwUnsupportedSyntax
      if goal.isAppOf ``Eq && !goal.getAppArgs[0]!.isConstOf ``Int then throwUnsupportedSyntax
      unless goal.find? (fun e => [``Width.image,``Width.Safe,``Width.result,``Width.Representable].any
          (fun n => e.isAppOf n)) |>.isSome do throwUnsupportedSyntax
      let previous ← getMainGoal
      evalTactic (← `(tactic| first
        | (solve | cpp_cast_range)
        | (apply Width.prove
           all_goals cpp_cast_range)
        | cpp_cast_range))
      if (← getGoals).contains previous then throwUnsupportedSyntax
      return
  let ctx ← Term.exprToSyntax view
  evalTactic (← `(tactic| cpp_numeric ($ctx)))

end Theseus.Framework.Integral
