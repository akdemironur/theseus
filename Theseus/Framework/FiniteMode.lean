import Theseus.Framework.FiniteSequence

namespace Theseus.Framework.Finite
open Logic Logic.Source

variable {p : Program} {id : String} {n z r : Int}
  {e : Expr} {yes no : Stmt} {tail : List Stmt} {P : Prop}

theorem Ready.take (test : Test p (single id n) e P) (hit : P)
    (more : Ready p id n (yes :: tail) z r) :
    Ready p id n (.branch e yes no :: tail) z r :=
  Ready.branch test (fun _ => more) (fun h => False.elim (h hit))

theorem Ready.pass (test : Test p (single id n) e P) (miss : ¬P)
    (more : Ready p id n (no :: tail) z r) :
    Ready p id n (.branch e yes no :: tail) z r :=
  Ready.branch test (fun h => False.elim (miss h)) (fun _ => more)

local syntax "cpp_finite_read" : tactic
macro_rules
| `(tactic| cpp_finite_read) =>
  `(tactic| (
    repeat' first
      | cpp_read_step
      | apply quotient rfl ⟨rfl,rfl,rfl⟩
      | apply remainder rfl ⟨rfl,rfl,rfl⟩
    all_goals first | rfl | (unfold Fits; decide +kernel) | decide +kernel))

local syntax "cpp_finite_test" : tactic
macro_rules
| `(tactic| cpp_finite_test) =>
  `(tactic| (
    first
      | apply Test.lt ⟨rfl,rfl,rfl⟩
      | apply Test.gt ⟨rfl,rfl,rfl⟩
      | apply Test.le ⟨rfl,rfl,rfl⟩
      | apply Test.ge ⟨rfl,rfl,rfl⟩
    all_goals cpp_finite_read))

local syntax "cpp_finite_step" : tactic
macro_rules
| `(tactic| cpp_finite_step) =>
  `(tactic| first
    | (apply Ready.ret
       focus cpp_finite_read
       all_goals rfl)
    | apply Ready.scope
    | (apply Ready.update
       focus first
         | exact Updates.skip
         | (apply Updates.assign; cpp_finite_read)
         | (apply Updates.inc rfl; unfold Fits; decide +kernel)
         | (apply Updates.dec rfl; unfold Fits; decide +kernel))
    | (apply Ready.take
       focus cpp_finite_test
       focus decide +kernel)
    | (apply Ready.pass
       focus cpp_finite_test
       focus decide +kernel))

open Lean Meta Elab Tactic

local elab "cpp_finite_enter " link:term : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let_expr Direct program key _ _ _ := target
    | throwError "expected a finite reference operation, found {target}"
  let d ← referenceTerm program key (some link)
  evalTactic (← `(tactic| refine Direct.prove $d rfl rfl (by decide) rfl ?_))

local elab "cpp_finite_split" : tactic => withMainContext do
  let .forallE _ _ (.forallE _ hyp _ _) _ ← instantiateMVars (← getMainTarget)
    | throwUnsupportedSyntax
  unless hyp.isAppOf ``Membership.mem do throwUnsupportedSyntax
  evalTactic (← `(tactic| first | exact eachNil | refine eachCons ?_ ?_))

macro "cpp_verify" " finite " " using " link:term : tactic =>
  `(tactic| (
    refine Table.mk ?_ ?_ ?_ ?_
    focus
      constructor
      repeat' cpp_finite_split
      all_goals try unfold Fits
      all_goals decide +kernel
    repeat' cpp_finite_split
    all_goals
      cpp_finite_enter $link
      repeat cpp_finite_step))

end Theseus.Framework.Finite
