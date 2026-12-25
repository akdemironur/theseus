import Theseus.Framework.NestedCall

namespace Theseus.Framework
open Library.Method Logic
open Lean Meta Elab Tactic

local elab "cpp_member_key " link:term:arg : tactic => withMainContext do
  let some (_,b,_) := (← instantiateMVars (← getMainTarget)).eq?
    | throwError "expected member classification"
  let_expr isMethod p name := b | throwError "expected isMethod"
  let defn ← linkedSource link p name
  evalTactic (← `(tactic| exact methodKey $defn rfl))

elab "cpp_nested_enter " link:term:arg " with " left:term:arg right:term:arg : tactic =>
    withMainContext do
  let_expr OrdinaryEffect p name _ _ _ _ _ _ := ← instantiateMVars (← getMainTarget)
    | throwError "expected OrdinaryEffect"
  let defn ← linkedSource link p name
  evalTactic (← `(tactic| (
    have first := $left
    have second := $right
    apply InMethod.enter $defn (.record _ _ _) first rfl rfl (.inl rfl) ⟨_,second.element⟩
    case enough => exact of_decide_eq_true rfl
    intro room)))

local syntax "cpp_nested_step " term:arg : tactic
macro_rules
| `(tactic| cpp_nested_step $link:term) =>
  `(tactic| first
    | apply InMethod.compareRoots
      case left | right => assumption
      case' rootL => try rfl
      case' rootR => try rfl
      case' free => try exact of_decide_eq_true rfl
      case' result => try rfl
      case' ty => try rfl
      case' plan => try rfl
      case' known => first
        | exact bne_self_eq_false _
        | exact bne_iff_ne.mpr (by assumption)
    | apply InMethod.skip
    | apply InMethod.braced
    | apply InMethod.ret rfl rfl
      apply thisValue
      case o => assumption
      case' ok => try simp [Arg.distinct]
    | apply Nested.unary
      case body => assumption
      case' method => cpp_member_key $link
      case receiver =>
        apply InMethod.addressThis
        case h => assumption
        case free => simp [Arg.distinct]
        case ty => rfl
    | apply Nested.call
      case body => assumption
      case receiver =>
        apply InMethod.addressOther
        case h => assumption
        case ty => rfl)

macro "cpp_nested_resume " link:term:arg : tactic =>
  `(tactic| focus
    repeat' cpp_nested_step $link
    all_goals try
      simp only [InMethod.branchScope,Extension.call,Extension.thenDo,Extension.scope,
        Extension.holes,Arg.cost]
      omega)

end Theseus.Framework
