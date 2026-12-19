import Theseus.Framework.Reference
import Theseus.Logic.IndexedRules

/-! A continuation rule for checked state changes. A transition does
not license dropping or inventing a heap fragment. Separate the update
from the obligation that the new resources actually satisfy the post. -/
namespace Theseus.Framework
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

theorem settle {p : Program} {s : State} {m out : Memory} {γ : GName}
    {k : Code} {vs : Stack} {w : Word} {P R : Assertion} {Q : Ensures}
    (e : Exit) (segment : Segment p s (resume k vs e out) w)
    (transfer : heap γ m ∗ P ⊢ |==> (heap γ out ∗ R))
    (post : R ⊢ Q e out w) :
    Rule γ p s m P k vs Q := by
  refine Rule.lift segment ?_
  iintro H
  imod transfer $$ H with ⟨W,R⟩
  imodintro
  iframe W
  iapply post $$ R

open Lean Meta Elab Tactic

private def settlePath (path arg stmt : Term) (withLaw : Bool) : TacticM Unit := focus do
  withMainContext do
    let_expr Rule _ _ _ _ _ k vs _ := ← instantiateMVars (← getMainTarget)
      | throwError "expected a state-indexed continuation rule"
    let expression ← Term.elabTerm stmt (some (mkConst ``Stmt))
    let location ← whnf (← mkAppM ``statementSite #[expression])
    let seg ← Term.elabTerm path none
    let_expr Segment _ _ final _ := ← whnf (← inferType seg)
      | throwErrorAt path "{location}: expected an all-choices segment"
    let_expr State.live pending stack _ := ← whnf final
      | throwErrorAt path "{location}: the machine stopped before the caller resumed"
    let (tag,e) ← if ← isDefEq pending k then do
        if ← isDefEq stack vs then pure (`fall,mkConst ``Exit.fall)
        else
          let_expr List.cons _ value _ := ← whnf stack
            | throwErrorAt path "{location}: missing returned value"
          pure (`normal,← mkAppM ``Exit.value #[value])
      else do
        let_expr List.cons _ head _ := ← whnf pending
          | throwErrorAt path "{location}: suspended continuation missing"
        match_expr ← whnf head with
        | Instr.propagate ex => pure (`exceptional,← mkAppM ``Exit.raised #[ex])
        | Instr.jump direction =>
          unless ← isDefEq direction (mkConst ``Jump.ret) do
            throwErrorAt path "{location}: loop control has not reached the caller"
          let_expr List.cons _ value _ := ← whnf stack
            | throwErrorAt path "{location}: missing return operand"
          pure (`returned,← mkAppM ``Exit.ret #[value])
        | _ => throwErrorAt path "{location}: pending instructions before cleanup finished"
    let exit ← Term.exprToSyntax e
    if withLaw then
      evalTactic (← `(tactic| refine settle $exit $path $arg ?post))
    else
      evalTactic (← `(tactic| refine settle (R:=$arg) $exit $path ?transfer ?post))
    let site := Name.mkSimple ((getStringValue? location).getD "unknown")
    for goal in ← getGoals do
      goal.setTag (tag ++ (← goal.getTag).eraseMacroScopes ++ site)

/-- Apply a proved transfer, leaving the exit-specific postcondition. -/
elab "cpp_settle " path:term " using " law:term " at " stmt:term : tactic =>
  settlePath path law stmt true

/-- Supply the desired resources. Transferring them and proving the
postcondition are separate goals at the statement's site. -/
elab "cpp_settle " path:term " yielding " resources:term " at " stmt:term : tactic =>
  settlePath path resources stmt false

end Theseus.Framework
