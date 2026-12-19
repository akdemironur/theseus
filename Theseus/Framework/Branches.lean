import Theseus.Logic.ReturnRules
import Theseus.Logic.JoinedCall
import Theseus.Logic.ManyRules

/-! Control at a branch and at a possibly throwing call. Both operands
must evaluate without changing the store. The joined call rule covers all
orders before the body segment is reused for the selected stack. -/
namespace Theseus.Framework.Branch
open Logic

variable {p : Program} {m out : Memory} {k : Code} {vs : Stack} {t : State}
  {i : Info} {fn : String} {lhs rhs : Expr} {a b result : Value} {w : List RollbackTrace.Event}

theorem select {e : Expr} {yes no : Stmt} {hit : Bool}
    (tested : Eval p e m (boolean hit) m) :
    To p (.live (.exec (.branch e yes no) :: k) vs m)
      (.live (.exec (if hit then yes else no) :: k) vs m) := by
  refine To.step (u:=.live (.eval e :: .choose e.info [.exec yes] [.exec no] :: k) vs m)
    rfl rfl ((tested _ _).trans ?_)
  cases hit
  · exact To.choose (b:=false) rfl
  · exact To.choose (b:=true) rfl

theorem braced {ss : List Stmt}
    (left : Eval p lhs m.enter a m.enter) (right : Eval p rhs m.enter b m.enter)
    (run : Segment p (.live (.invoke i fn [0,1] :: .drop :: (ss.map Instr.exec ++ .leave :: k))
        (b :: a :: vs) m.enter) t w)
    (changed : .live (.invoke i fn [0,1] :: .drop :: (ss.map Instr.exec ++ .leave :: k))
        (b :: a :: vs) m.enter ≠ t) :
    Segment p (.live (.exec (.block (.eval (.call i fn [lhs,rhs]) :: ss)) :: k) vs m) t w := by
  refine Arguments.block.trans ?_
  refine Segment.trans (v:=[]) (t:=.live (.eval (.call i fn [lhs,rhs]) :: .drop ::
    (ss.map Instr.exec ++ .leave :: k)) vs m.enter) (Segment.one rfl rfl) ?_
  exact Segment.call2 run changed left right

theorem discard (left : Eval p lhs m a m) (right : Eval p rhs m b m)
    (run : Segment p (.live (.invoke i fn [0,1] :: .drop :: k) (b :: a :: vs) m)
      (.live (.drop :: k) (result :: vs) out) w) :
    Segment p (.live (.exec (.eval (.call i fn [lhs,rhs])) :: k) vs m) (.live k vs out) w := by
  have enter : To p (.live (.exec (.eval (.call i fn [lhs,rhs])) :: k) vs m)
      (.live (.eval (.call i fn [lhs,rhs]) :: .drop :: k) vs m) := Segment.one rfl rfl
  have pop : To p (.live (.drop :: k) (result :: vs) out) (.live k vs out) := Segment.one rfl rfl
  simpa only [List.nil_append,List.append_nil] using
    enter.trans ((Segment.call2 run (by intro h; cases h) left right).trans pop)

end Theseus.Framework.Branch
