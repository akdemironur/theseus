import Theseus.Logic.IndexedRules
import Theseus.Logic.ManyRules
import Theseus.Logic.Arguments

/-! Loops with a spatial invariant and a natural variant. The relation
can associate different assertions with different stores at the same
rank. A body may use any Iris rules that establish the next iteration. -/
noncomputable section
namespace Theseus.Logic.Indexed

open Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {m out : Memory} {P Q R : Assertion}
  {k : Code} {vs : Stack} {w : Word} {Φ : Post} {test : Expr} {body : Stmt}

theorem wp_call2 {i : Info} {f : String} {a b : Expr} {x y : Value}
    (left : Eval p a m x m) (right : Eval p b m y m)
    (invoke : ∀ order args, gather order args = ([x,y],vs) →
      P ⊢ wp p (.live (.invoke i f order :: k) args m) w Φ) :
    P ⊢ wp p (.live (.eval (.call i f [a,b]) :: k) vs m) w Φ :=
  Arguments.call2 (C := fun s => iprop(P ⊢ wp p s w Φ))
    (fun _ _ => To.wp) wp_call_orders left right invoke

/-- The body of a while loop executes before a silent back edge. -/
theorem wp_iteration (step : Exec p body m out)
    (next : P ⊢ wp p (.live (loopTest test body .skip ++ k) vs out) w Φ) :
    P ⊢ wp p (.live (loopBody test body .skip ++ k) vs m) w Φ := by
  apply To.wp _ next
  refine (step _ _).trans ?_
  refine To.step (u := .live (.exec .skip :: (loopTest test body .skip ++ k)) vs out) rfl rfl ?_
  exact Exec.skip _ _

theorem wp_while {n : Nat} (I : Nat → Memory → Assertion → Prop)
    (guard : ∀ r cur H, I r cur H → Eval p test cur (boolean (decide (0 < r))) cur)
    (exit : ∀ cur H, I 0 cur H → H ⊢ wp p (.live k vs cur) w Φ)
    (step : ∀ r cur H, I (r+1) cur H →
      (∀ after H', I r after H' → H' ⊢ wp p (.live (loopTest test body .skip ++ k) vs after) w Φ) →
      H ⊢ wp p (.live (loopBody test body .skip ++ k) vs cur) w Φ)
    (start : I n m P) :
    P ⊢ wp p (.live (.exec (.loop test body .skip true) :: k) vs m) w Φ := by
  apply To.wp (t := .live (loopTest test body .skip ++ k) vs m)
  · exact Segment.one rfl rfl
  induction n generalizing m P with
  | zero =>
    refine To.wp ?_ (exit m P start)
    exact (guard _ _ _ start _ _).trans (To.choose (b := false) rfl)
  | succ r ih =>
    refine To.wp ?_ (step _ _ _ start (fun _ _ h => ih h))
    exact (guard _ _ _ start _ _).trans (To.choose (b := true) rfl)

/-- Retain both the spatial precondition and its caller frame after
learning a pure fact. The remaining derivation need not be in proof mode. -/
theorem inspect {φ : Prop} (read : P ⊢ ⌜φ⌝) (proof : φ → (P ∗ R ⊢ Q)) :
    P ∗ R ⊢ Q := by
  iintro ⟨P,R⟩
  ihave %fact := read $$ P
  iapply proof fact $$ [$P $R]

end Theseus.Logic.Indexed
