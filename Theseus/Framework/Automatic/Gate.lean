import Theseus.Framework.Automatic.Read
import Theseus.Framework.Automatic.Finish

/-! Short circuit evaluation with an effectful operand on either side.
    The stop value determines which path executes the second expression.
    On the other path the first operation's resources stay live. -/
noncomputable section
namespace Theseus.Framework.Automatic
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {α : Type} {L : Ledger α} {p : Program} {xs ys zs : List α}
  {n a d : Nat} {e f : Expr} {i : Info} {b stop : Bool} {w : Value}

/-- For `&&` stop at false, for `||` stop at true. -/
inductive Right (L : Ledger α) (p : Program) (ys : List α) (n : Nat)
    (stop : Bool) (f : Expr) : Bool → Value → List α → Nat → Prop
  | short : Right L p ys n stop f stop (boolean stop) ys 0
  | more {w : Value} {zs : List α} {d : Nat} (read : Expression L p ys n f w zs d) :
      Right L p ys n stop f (!stop) w zs d

theorem Expression.gate (stop : Bool)
    (test : Expression L p xs n e (boolean b) ys a)
    (right : Right L p ys (n+a) stop f b w zs d) :
    Expression L p xs n (.binary i (if stop then "||" else "&&") e f) w zs (a+d) := by
  intro m rest γ k vs h ord hist Q R next
  let action := if stop then Instr.choose i [.push (.num 1)] [.eval f]
                else Instr.choose i [.eval f] [.push (.num 0)]
  have start : To p (.live (.eval (.binary i (if stop then "||" else "&&") e f) :: k) vs m)
      (.live (.eval e :: action :: k) vs m) := by
    cases stop <;> exact Segment.one rfl rfl
  apply start.wp
  have ordinary : Object.Ordinary (action :: k) := by cases stop <;> exact fun _ _ => ord _ _
  rw [← Nat.add_assoc] at next
  cases right with
  | short =>
    refine test.finishWith (.value (boolean b)) (action :: k) vs h ordinary ?_ hist Q R next
    intro out _
    iintro _
    ipureintro
    cases b <;> exact To.step rfl rfl (Segment.one rfl rfl)
  | more read =>
    apply test γ (action :: k) vs h ordinary hist Q R
    intro exit out ev
    unfold result
    iintro ⟨W,⟨%facts,A⟩,F⟩
    obtain ⟨rfl,rfl,after⟩ := facts
    simp only [resume,List.append_nil]
    have take : To p (.live (action :: k) (boolean (!stop) :: vs) out)
        (.live (.eval f :: k) vs out) := by
      cases stop <;> exact Segment.one rfl rfl
    iapply take.wp (read γ k vs after ord hist Q R next) $$ [$W $A $F]

theorem Expression.negate (test : Expression L p xs n e (boolean b) ys a) :
    Expression L p xs n (.unary i "!" false e) (boolean (!b)) ys a := by
  intro m rest γ k vs h ord hist Q R next
  let action := Instr.unary i "!" false
  have start : To p (.live (.eval (.unary i "!" false e) :: k) vs m)
      (.live (.eval e :: action :: k) vs m) := Segment.one rfl rfl
  apply start.wp
  refine test.finishWith (.value (boolean (!b))) (action :: k) vs h
    (fun _ _ => ord _ _) ?_ hist Q R next
  intro out _
  iintro _
  ipureintro
  cases b <;> exact Segment.one rfl rfl

/-- Lift a memory-preserving evaluation into the caller ledger, keeping
all resources and recording no allocation or exit. -/
theorem Expression.ofSilent (eval : Silent p e w) :
    Expression L p xs n e w xs 0 := by
  intro m rest γ k vs before _
  refine Rule.lift (out := m) (exit := .value w) (eval m before.runtime k vs) ?_
  iintro ⟨W,X⟩
  imodintro
  unfold result
  iframe W X
  ipureintro
  exact ⟨rfl,rfl,before⟩

theorem Expression.literalInt {x : Int} (ok : literal i x = .num x) :
    Expression L p xs n (.lit i x) (.num x) xs 0 := by
  rw [← ok]
  exact ofSilent (fun _ _ => Eval.lit)

theorem Local.literalInt {x : Int} (ok : literal i x = .num x) :
    Local L p xs n (.lit i x) x := by
  intro m rest γ h
  iintro _
  ipureintro
  rw [← ok]
  exact Eval.lit

end Theseus.Framework.Automatic
