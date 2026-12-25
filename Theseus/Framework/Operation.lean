import Theseus.Framework.Reference

/-! Canonical reference contracts retain the all-choices machine segment.
This lets a concurrent pool suspend a worker at any instruction boundary
and change its ownership interpretation at release. -/
namespace Theseus.Framework
open Logic

def Operation (p : Program) (name : String) (f : Int → Int) : Prop :=
  ∀ {x m a b}, HasInt m a b x → Canonical m a x → Fits x →
    ∀ i k vs, To p (.live (.invoke i (refName name) [0] :: k) (.loc a :: vs) m)
      (.live k (.num (f x) :: vs) (putInt m a b (f x)))

variable {p : Program} {name id : String} {f : Int → Int} {ss : List Stmt}

theorem Definition.operation (d : Definition p) (key : d.key = refName name)
    (shape : d.fn = ⟨refName name,[⟨id,.int,true⟩],.int,.block ss,false⟩)
    (free : id ≠ "this") (direct : isVirtual (refName name) = false)
    (body : ∀ x : Int, Fits x → Source.Body p id x ss (f x) (f x)) :
    Operation p name f := by
  have found := d.found
  rw [key,shape] at found
  exact fun x m a b h canon ok i k vs => (body x ok).invoke found free direct h canon i k vs

open Lean Meta Elab Tactic

private def enterOperation (l : Option Syntax) : TacticM Unit := withMainContext do
  let_expr Operation p name f := ← instantiateMVars (← getMainTarget)
    | throwUnsupportedSyntax
  let d ← referenceTerm p name l
  let eff ← Term.exprToSyntax (← whnf f)
  evalTactic (← `(tactic| (
    refine Definition.operation (f := $eff) $d rfl rfl (by decide) rfl ?_
    intro x h)))

@[tactic cppEnter] private def enterProtected : Tactic := fun _ => enterOperation none
@[tactic cppEnterUsing] private def enterLinkedProtected : Tactic := fun stx =>
  enterOperation (some stx[2])

end Theseus.Framework
