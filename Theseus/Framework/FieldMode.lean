import Theseus.Framework.FieldSteps
import Theseus.Framework.Reference

/-! Open method effects on physical memory. A body proof is universally
quantified over callers, operand schedules, continuations and stack tails.
The remaining Iris rule uses the concrete result to justify its update. -/
namespace Theseus.Framework
open Logic Logic.Indexed Library.Method

def FieldEffect (p : Program) (name : String) (a : Addr) (args : List Value)
    (m out : Memory) (v : Value) (cost : Nat) : Prop :=
  ∀ {i order stack k vs}, gather order stack = (.ptr a :: args,vs) →
    dispatchPhase m (.loc a) k = .loc a → m.blocks.size + cost ≤ 2^31 →
    To p (.live (.invoke i name order :: k) stack m)
      (.live k (v :: vs) (padded out cost))

variable {m : Memory} {a d : Addr} {b c : Block} {cls key : String} {g : Nat} {t : Ty}
  {v : Value}

theorem MemberSlot.runtime (h : MemberSlot m a d cls key b c g t v) : m.constantFloor = none :=
  h.cell.runtime

private def fieldStep : Lean.Elab.Tactic.TacticM Unit := do
  Lean.Elab.Tactic.evalTactic (← `(tactic| first
    | apply MethodBody.returnField
      case slot => assumption
      case' valid => try simp [Arg.distinct]
      case' ok => try (intro eq; cases eq)
      case' result => try rfl
    | apply MethodBody.savedValue
      case one => rfl
      case' runtime => try assumption
    | apply MethodBody.fall rfl (by exact of_decide_eq_true rfl)
    | apply MethodBody.saveField
      case slot => assumption
      case' valid => try simp [Arg.distinct]
      case' free => try exact of_decide_eq_true rfl
      case' room => try (simp only [Arg.cost]; omega)
    | apply MethodBody.writeField
      case slot => assumption
      case' valid => try simp [Arg.distinct]
      case' free => try simp [PrivatePointer.free]
      case' rhs =>
        first
          | exact MethodBody.nullValue rfl
          | (apply MethodBody.inputPointer; try assumption)
    | apply MethodBody.delete
      case ok => assumption
      case' one => try (intro; first | rfl | contradiction)
      case' read =>
        apply MemberSlot.read (localPtr := .none)
        case h => assumption
        case' valid => try simp [Arg.distinct]
        case free => trivial
        case' ok => try (intro eq; cases eq)))

private def position : List Stmt → String
  | .ret (some e) :: _ | .eval e :: _ | .seq [.decl _ e] :: _ => e.info.atLoc
  | _ => ""

open Lean Meta Elab Tactic

elab "cpp_field_step" : tactic => withMainContext do
  let_expr MethodBody _ _ _ _ _ _ ss _ _ _ _ := ← instantiateMVars (← getMainTarget)
    | throwError "expected an open method block"
  let siblings := (← getGoals).drop 1
  let site ← withTransparency .all do
    whnf (← mkAppM ``position #[ss])
  fieldStep
  if let some loc := getStringValue? site then
    unless loc.isEmpty do
      for g in ← getGoals do
        unless siblings.contains g || (← g.getType).isAppOf ``MethodBody do
          g.setTag ((← g.getTag) ++ Name.mkSimple loc)


def linkedSource (link : TSyntax `term) (p name : Lean.Expr) (isLayout := false) : TacticM (TSyntax `term) := do
  let ln ← Term.elabTerm link none
  let_expr Header.Linked header q := ← inferType ln | throwError "expected Header.Linked"
  unless ← isDefEq p q do throwError "wrong linked program"
  let query ← mkAppM (if isLayout then ``layout else ``definition) #[header,name]
  unless (← whnf query).isAppOf ``Except.ok do throwError "missing or ambiguous {name}"
  let source ← mkAppM ``checked #[query,← mkEqRefl (mkConst ``Bool.true)]
  Term.exprToSyntax (← mkAppM (if isLayout then ``Layout.link else ``Definition.link) #[source,ln])

elab "cpp_field_enter " link:term:arg " with " evidence:term:arg : tactic => withMainContext do
  let_expr FieldEffect p name _ args _ _ _ _ := ← instantiateMVars (← getMainTarget)
    | throwError "expected an open field effect"
  let defn ← linkedSource link p name
  let arg ← if (← whnf args).isAppOf ``List.nil then `(term| Arg.none)
    else `(term| Arg.pointer _ _)
  evalTactic (← `(tactic| (
    intro i order stack k vs gathered phase room
    have source := $evidence
    have rt := MemberSlot.runtime source
    apply MethodBody.enter $defn $arg (MemberSlot.direct source)
      rfl rfl (.inl rfl) trivial gathered phase
    case' room => try (simp only [Arg.cost]; omega))))

local syntax "cpp_field_fact " term:arg : tactic
macro_rules
| `(tactic| cpp_field_fact $h:term) =>
  `(tactic| (have extra := $h
             try have rt := MemberSlot.runtime extra))

syntax "cpp_fields " term:arg " [" term,+ "]" : tactic
macro_rules
| `(tactic| cpp_fields $link [$first]) =>
  `(tactic| (cpp_field_enter $link with $first; repeat' cpp_field_step))
| `(tactic| cpp_fields $link [$first, $others,*]) =>
  `(tactic| (
    cpp_field_enter $link with $first
    $[cpp_field_fact ($others)]*
    repeat' cpp_field_step))

end Theseus.Framework
