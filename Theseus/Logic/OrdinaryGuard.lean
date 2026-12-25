import Theseus.Logic.ManyRules
import Theseus.Logic.OrdinaryEval

/-! Short-circuit conditions and comparisons that can call a method.
The right operand is stable across both possible evaluation orders. -/
namespace Theseus.Logic.Indexed.OrdinaryEval

variable {p : Program} {e rhs : Expr} {i : Info} {m mid out : Memory} {v : Value} {hit : Bool}

theorem andSkip (left : OrdinaryEval p e m (boolean false) mid) :
    OrdinaryEval p (.binary i "&&" e rhs) m (boolean false) mid := by
  intro k vs phase
  let branch := Instr.choose i [.eval rhs] [.push (.num 0)]
  refine To.step (u := .live (.eval e :: branch :: k) vs m) rfl rfl ?_
  refine (left (branch :: k) vs phase).trans ?_
  exact (To.choose (b := false) rfl).trans (Segment.one rfl rfl)

theorem andThen (left : OrdinaryEval p e m (boolean true) mid)
    (right : OrdinaryEval p rhs mid (boolean hit) out) :
    OrdinaryEval p (.binary i "&&" e rhs) m (boolean hit) out := by
  intro k vs phase
  let branch := Instr.choose i [.eval rhs] [.push (.num 0)]
  refine To.step (u := .live (.eval e :: branch :: k) vs m) rfl rfl ?_
  refine (left (branch :: k) vs phase).trans ((To.choose (b := true) rfl).trans ?_)
  exact right _ _ phase

open CoreLife in
/-- Evaluate a comparison in both operand orders. The key is stable
    before and after the left operand. A scalar evaluation would require
    a form for both operands, so either one can rule it out. -/
theorem compareBoth {l r : Expr} {info : Info} {x y : Int} {op : String} {result : Value}
    (first : OrdinaryEval p l m (.num x) out) (key : Eval p r m (.num y) m)
    (later : Eval p r out (.num y) out)
    (plan : callTree? l = none) (plain : binaryCode info op l r = ordinaryCode info op l r)
    (compute : binaryOp out info.ty op (.num x) (.num y) = .ok (out,result))
    (flat : ∀ t, ¬Theseus.Scalar.Form p (.binary info op l r) t) :
    OrdinaryEval p (.binary info op l r) m result out := by
  intro k vs phase
  have missing : callTree? (.binary info op l r) = none := by
    cases ok : reversible op <;> simp [callTree?,plan,ok]
  apply Segment.next (w := []) (v := []) (fun _ _ => rfl)
  intro u hu
  cases hu with
  | binary choice =>
    have ordinary : binaryCode info op l r = [.eval l,.eval r,.binary info op false] := by
      rw [plain]
      simp [ordinaryCode,missing]
    rw [← plan_iff.mp choice,ordinary]
    refine (first (.eval r :: .binary info op false :: k) vs phase).trans
      ((later _ _).trans (Segment.one ?_ rfl))
    change [applyBinary info op false k (.num y :: .num x :: vs) out] = _
    simp [applyBinary,operands,compute]
  | rightFirst =>
    refine (key _ _).trans ((first (.binary info op true :: k) (.num y :: vs) phase).trans
      (Segment.one ?_ rfl))
    change [applyBinary info op true k (.num x :: .num y :: vs) out] = _
    simp [applyBinary,operands,compute]
  | interleave _ ht _ | nestedOrder _ ht _ _ _ => rw [missing] at ht; contradiction
  | scalarOrder _ reg _ => exact (flat _ reg.2.1).elim

theorem unequal {l r : Expr} {info : Info} {x y : Int} (first : OrdinaryEval p l m (.num x) out) (key : Eval p r m (.num y) m)
    (later : Eval p r out (.num y) out)
    (plan : callTree? l = none) (flat : ∀ term, ¬Theseus.Scalar.Form p r term) :
    OrdinaryEval p (.binary info "!=" l r) m (boolean (x != y)) out := by
  refine compareBoth first key later plan rfl rfl ?_
  intro _ form
  cases form with
  | binary _ _ _ right => exact flat _ right

end Theseus.Logic.Indexed.OrdinaryEval
