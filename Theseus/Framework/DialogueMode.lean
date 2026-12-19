import Theseus.Framework.DialogueTests
import Theseus.Framework.Client

/-! Common interpretation of a method protocol. A downstream module
    supplies rules only for receiver-specific operations and entry,
    reservation and cleanup. It can extend the pattern of supported
    expressions with proved rules. -/
namespace Theseus.Framework.Dialogue
open Logic Logic.Indexed

variable {p : Program} {i : Info} {e f : Expr} {v : Int} {loc : String}

theorem noRegion (h : ∀ t, ¬Scalar.Form p e t) :
    Scalar.region? p i "!=" e f = none := by
  cases eq : Scalar.region? p i "!=" e f with
  | none => rfl
  | some t =>
    have form := (Scalar.region_iff.mp eq).2.1
    cases form with
    | binary _ _ left _ => exact (h _ left).elim

theorem literalInt (fit : Fits v) :
    ∀ m, Eval p (.lit ⟨.int,.prvalue,loc⟩ v) m (.num v) m := by
  intro m
  rw [← Automatic.Site.literal_int loc fit]
  exact Eval.lit

theorem literalUnsigned {pos : String} (fit : Fits v) (nonnegative : 0 ≤ v) :
    ∀ m, Eval p (.cast ⟨.ulong,.prvalue,pos⟩ "IntegralCast"
      (.lit ⟨.int,.prvalue,loc⟩ v)) m (.num v) m := by
  intro m
  refine Eval.cast (literalInt fit m) (by decide) ?_
  change castValue m .ulong "IntegralCast" (.num v) = _
  change (Except.ok (.num (v % 2^64)) : Checked Value) = _
  unfold Fits at fit
  rw [Int.emod_eq_of_lt nonnegative (by omega)]

theorem Run.statement {α β : Type} {d : Protocol α β} {x y : α} {r : β}
    {a n : Nat} {ss : List Stmt} {answer : Int}
    (head : Do p d x (.eval e) y a)
    (room : n+a ≤ 2^31) (tail : Run p d y r (n+a) ss answer) :
    Run p d x r n (.eval e :: ss) answer :=
  Run.next head room tail

open Lean Meta Elab Tactic

/-- Separate extensions from generic expression rules. On a residual
    expression, label both the head goal and newly created premises. -/
elab "cpp_dialogue_step " plugin:tacticSeq : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  let old := (← getGoals).drop 1
  let mut site := ""
  if goal.isAppOf ``Run || goal.isAppOf ``Read || goal.isAppOf ``Do then
    let args := goal.getAppArgs
    if args[4]!.hasExprMVar then throwUnsupportedSyntax
    if goal.isAppOf ``Read then
      let info ← mkAppM ``Theseus.Expr.info #[args[5]!]
      let loc ← whnf (← mkAppM ``Info.atLoc #[info])
      site := (getStringValue? loc).getD ""
    evalTactic (← `(tactic| first
      | apply Run.branch
      | apply Run.statement
      | apply Read.negate
      | apply Read.disjoin
      | apply Read.unequal
      | ($plugin)))
  else if goal.hasExprMVar then throwUnsupportedSyntax
  else
    evalTactic (← `(tactic| first
      | rfl
      | exact of_decide_eq_true rfl
      | (unfold Fits; exact of_decide_eq_true rfl)
      | apply literalInt
      | apply literalUnsigned
      | apply noRegion
      | ($plugin)))
  if !site.isEmpty then
    for g in ← getGoals do
      unless old.contains g do g.setTag ((← g.getTag) ++ Name.mkSimple site)

def report (goals : List MVarId) : TacticM Unit := do
  for sub in goals do
    sub.withContext do
      let target ← instantiateMVars (← sub.getType)
      if target.isAppOf ``Read then
        let info ← mkAppM ``Theseus.Expr.info #[target.getAppArgs[5]!]
        let loc ← whnf (← mkAppM ``Info.atLoc #[info])
        let site := (getStringValue? loc).getD "expression"
        sub.setTag (Name.mkSimple s!"{site}: check selected method, precondition and result")

end Theseus.Framework.Dialogue
