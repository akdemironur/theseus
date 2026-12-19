import Theseus.Framework.MemberInitializer

/-! Constructor entry is driven by the linked definition and its layout.
Selects the field initializer from the imported body. All operand and
reservation premises remain Lean goals if local facts are insufficient. -/
namespace Theseus.Framework
open Library.Method
open Lean Meta Elab Tactic

elab "cpp_ctor_shape " link:term:arg : tactic => withMainContext do
  let_expr Destination.Constructor d p name _ _ := ← instantiateMVars (← getMainTarget)
    | throwError "expected a constructor definition"
  let source ← linkedSource link p name
  let layout ← linkedSource link p (← mkAppM ``Destination.cls #[d]) true
  evalTactic (← `(tactic| (
    apply Destination.Constructor.select $source $layout
    case matchFn => rfl
    case matchCls => rfl
    case record => rfl
    case body => rfl
    case abi => with_unfolding_all rfl
    case field => rfl
    case explicit => rfl
    case named => rfl
    case notMain => exact of_decide_eq_true rfl
    case' distinct => try simp [Arg.distinct]
    case' simple => try (intros; rfl))))

macro "cpp_publish " link:term:arg h:term:arg " using " arg:term:arg " spending " n:term:arg : tactic =>
  `(tactic| (
    apply Destination.build $arg _ _ $n $h
    case ctor => cpp_ctor_shape $link
    case' ty => try assumption
    case' args => try with_unfolding_all rfl
    case' valid => first | trivial | (exact ⟨_,Direct.element (by assumption)⟩) | skip
    case' room => try (simp only [Arg.cost]; omega)
    case' cost => try (first | exact .inl rfl | exact .inr rfl)
    case' after => try assumption
    case' initial => first
      | exact Destination.pointerInput (by assumption)
      | exact Destination.Initializer.eval (MethodBody.nullValue rfl)
      | (apply Destination.otherInput
         case' h => try assumption
         case' source => try assumption
         case' call => try assumption
         case' apart => try assumption
         case' ordinary => try assumption
         case' ty => try rfl
         case' room => try omega)
      | skip))

end Theseus.Framework
