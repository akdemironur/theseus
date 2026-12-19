import Theseus.Library.Ring.WeightedLoop
import Theseus.Library.Ring.ClientReturn
import Theseus.Library.Ring.LiteralPush

/-! The six lvalue pushes and two automatic accumulators that enclose
the weighted client's iterator loop. -/
namespace Theseus.Library.Ring.Client.Weighted
open Logic Logic.Indexed

def guardExpr (f : String) : Expr :=
  let atVar := loc f 6 19
  .binary ⟨.bool,.prvalue,atVar⟩ "<="
    (.cast ⟨.int,.prvalue,atVar⟩ "LValueToRValue" (var atVar "d18" .int))
    (.lit ⟨.int,.prvalue,loc f 6 24⟩ 6)

def increment (op arg id : String) : Stmt :=
  .eval (.unary ⟨.int,.lvalue,op⟩ "++" false (var arg id .int))

def increase (f : String) := increment (loc f 6 27) (loc f 6 29) "d18"
def insertCall (f : String) := push (loc f 6 32) (loc f 6 50) "d17" "d18"
def insertion (f : String) := Stmt.block [.eval (insertCall f)]
def filling (f : String) :=
  Stmt.block [Automatic.Site.localInt "d18" (loc f 6 16) 1,
    .loop (guardExpr f) (insertion f) (increase f) true]

def finalRead (f : String) := localReturn (loc f 13 10) "d20"
def compute (f : String) := [traversal f, finalRead f]
def setup (f : String) :=
  Automatic.Site.localInt "d19" (loc f 7 16) 1 ::
  Automatic.Site.localInt "d20" (loc f 8 16) 0 :: compute f

def tail (f : String) := filling f :: setup f

def insertMany (n : Nat) : Nat → List Int → Int → List Int
  | 0, xs, _ => xs
  | r+1, xs, x => insertMany n r (Model.window n xs x) (x+1)

theorem inserted : insertMany 4 6 [] 1 = [3,4,5,6] := by decide

variable {p : Program} {m : Memory} {i : Nat} {b : Block} {x : Int} {id : String}

theorem inc (op arg : String) (name : m.lookup id = .ok (.loc ⟨i,0⟩))
    (slot : Slot m ⟨i,0⟩ b 0 .int .live (.num x)) (fits : Fits (x+1)) :
    Exec p (increment op arg id) m (put m ⟨i,0⟩ b (.num (x+1))) := by
  let info : Info := ⟨.int,.lvalue,op⟩
  let e := var arg id .int
  let a := Addr.mk i 0
  have proof : Eval p (.unary info "++" false e) m (.loc a) (put m a b (.num (x+1))) := by
    intro k vs
    refine To.step (u := .live (.eval e :: .unary info "++" false :: k) vs m) rfl rfl ?_
    have read : Eval p e m (.loc a) m := Eval.var name
    refine (read _ _).trans (Segment.one ?_ rfl)
    change [applyUnary info "++" false k (.loc a :: vs) m] = _
    have add : binaryValue m .int "+" (.num x) (.num 1) = .ok (.num (x+1)) := arithmetic_int fits
    simp [applyUnary,Theseus.pop,unaryOp,info,checked,Bind.bind,Except.bind,a,slot.modifiable,
      slot.load (by intro eq; cases eq),Pure.pure,Except.pure,add,slot.write]
  intro k vs
  refine To.step (u := .live (.eval (.unary info "++" false e) :: .drop :: k) vs m) rfl rfl ?_
  exact (proof _ _).trans (Segment.one rfl rfl)

theorem test (f : String) (name : m.lookup "d18" = .ok (.loc ⟨i,0⟩))
    (slot : Slot m ⟨i,0⟩ b 0 .int .live (.num x)) :
    Eval p (guardExpr f) m (.num (if x ≤ 6 then 1 else 0)) m := by
  refine Eval.binary (eval_read (Eval.var name) slot (by intro eq; cases eq))
    (y := 6) ?_ rfl rfl rfl ?_
  · rw [← Automatic.Site.literal_int (loc f 6 24) (show Fits 6 by unfold Fits; omega)]
    exact Eval.lit
  change Except.ok (m,boolean (x ≤ 6)) = _
  simp [boolean]

end Theseus.Library.Ring.Client.Weighted
