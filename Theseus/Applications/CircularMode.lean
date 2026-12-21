import Theseus.Library.Ring.Provision
import Theseus.Applications.CircularLoops
import Theseus.Framework.DialogueMode

/-! Install the public span interface in the generic protocol interpreter.
    The only contract-specific choices are method keys, supported argument
    forms and lifetime transitions. Cumulative budgets, expression
    decomposition, control flow and results are computed by the framework. -/
namespace Theseus.Applications.Circular
open Framework Framework.Dialogue Library Library.Ring Logic
open Library.Ring.Client (self)

variable {p : Program} {V : View} {A : Attachment} {I : IteratorView} {L : IteratorLifetime I}

theorem noMethod {i : Info} {name pos id : String} {r : Bool} :
    ∀ t, ¬Theseus.Scalar.Form p (.call i name [self pos id r]) t := by
  intro t bad
  cases bad with
  | invoke _ _ inner => cases inner

theorem noEnd {pos id : String} {side : End} :
    ∀ t, ¬Theseus.Scalar.Form p (endValue pos id side) t := by
  intro t bad
  cases bad with
  | cast _ _ inner => exact noMethod _ inner

theorem inspect {xs : List Int} {n : Nat} {u o pos : String}
    (side : End) (spec : BorrowEnd p V side)
    (someValue : xs[side.index xs.length]?.isSome = true) :
    Read p (focus V A u o n) xs (endValue pos o side)
      (.num (xs[side.index xs.length]?.getD 0)) xs side.cost := by
  refine inspectEnd side spec pos ?_
  cases h : xs[side.index xs.length]? with
  | some x => rfl
  | none => simp [h] at someValue

macro "cpp_circular_use " contract:term : tactic =>
  do
    let spec ← `(term| API.toSpec $contract)
    let ops ← `(term| Spec.toOperations $spec)
    `(tactic| first
      | assumption
      | apply (ask $ops .used)
      | apply (ask $ops .limit)
      | apply (ask $ops .empty)
      | apply (ask $ops .full)
      | apply (takeFirst $ops)
      | apply (inspect .front (API.borrow $contract .front))
      | apply (inspect .back (API.borrow $contract .back))
      | apply (materialize $ops)
      | apply (noMethod (r := true)) | apply (noMethod (r := false))
      | apply (noEnd (side := .front)) | apply (noEnd (side := .back))
      | apply (Loops.rangeLoop $ops)
      | apply Loops.declare
      | apply (Loops.registerReturn $spec)
      | apply (Loops.visit (API.toIterators $contract))
      | apply Loops.Sum.cons | exact Loops.Sum.nil
      | apply save
      | apply (savedReturn $spec)
      | apply (readReturn $spec))

open Lean Meta Elab Tactic

elab "cpp_circular " contract:term : tactic => do
  let old := (← getGoals).drop 1
  evalTactic (← `(tactic| focus (
    apply start (API.toSpec $contract)
    case entry => first | assumption | rfl
    case' args => apply arguments
    repeat' cpp_dialogue_step (cpp_circular_use $contract))))
  report ((← getGoals).filter (!old.contains ·))

@[tactic Theseus.Framework.cppClient] def client : Tactic := fun _ => withMainContext do
  let_expr VerifiedMain p _ _ := ← instantiateMVars (← getMainTarget) | throwUnsupportedSyntax
  let mut found := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    match_expr decl.type with
    | API q _ _ _ _ =>
      if ← isDefEq q p then found := found.push (decl.toExpr, false)
    | Library.Ring.Client.Provided q _ _ _ _ =>
      if ← isDefEq q p then found := found.push (decl.toExpr, true)
    | _ => pure ()
  if found.isEmpty then throwUnsupportedSyntax
  unless found.size == 1 do
    (← getMainGoal).setTag (Name.mkSimple "ambiguous contracts for this program")
    return
  let (proof, paired) := found[0]!
  let term ← Term.exprToSyntax proof
  if paired then
    evalTactic (← `(tactic| (
      obtain ⟨ops,recovered⟩ := $term
      cpp_circular ops)))
  else
    evalTactic (← `(tactic| cpp_circular $term))

end Theseus.Applications.Circular
