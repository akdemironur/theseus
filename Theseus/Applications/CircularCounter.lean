import Theseus.Applications.CircularReturn

/-! A counted insertion loop, with both bounds, all declaration identities
    and locations and the initial logical sequence left as parameters. -/
noncomputable section
namespace Theseus.Applications.Circular.Loops
open Logic Logic.Indexed Iris Iris.BI Framework Framework.Borrowed Framework.Dialogue Library Library.Ring
open Library.Ring.Client (var push read)
local bi (IProp CppGF)

structure Counter where
  u : String
  o : String
  t : String
  lo : Int
  hi : Int
  init : String
  check : String
  stop : String
  inc : String
  idx : String
  op : String
  arg : String

def guardExpr (f : Counter) : Expr :=
  let atVar := f.check
  .binary ⟨.bool,.prvalue,atVar⟩ "<="
    (.cast ⟨.int,.prvalue,atVar⟩ "LValueToRValue" (var atVar f.t .int))
    (.lit ⟨.int,.prvalue,f.stop⟩ f.hi)

def increment (op arg id : String) : Stmt :=
  .eval (.unary ⟨.int,.lvalue,op⟩ "++" false (var arg id .int))

def increase (f : Counter) := increment (f.inc) (f.idx) f.t
def insertCall (f : Counter) := push (f.op) (f.arg) f.o f.t
def insertion (f : Counter) := Stmt.block [.eval (insertCall f)]
def filling (f : Counter) :=
  Stmt.block [Automatic.Site.localInt f.t (f.init) f.lo,
    .loop (guardExpr f) (insertion f) (increase f) true]

def insertMany (n : Nat) : Nat → List Int → Int → List Int
  | 0, xs, _ => xs
  | r+1, xs, x => insertMany n r (Model.window n xs x) (x+1)

variable {p : Program} {m : Memory} {i : Nat} {b : Block} {x : Int} {id : String}

theorem inc (op arg : String) (name : m.lookup id = .ok (.loc ⟨i,0⟩))
    (slot : Indexed.Slot m ⟨i,0⟩ b 0 .int .live (.num x)) (fits : Fits (x+1)) :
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

theorem test (f : Counter) (upper : Fits f.hi) (name : m.lookup f.t = .ok (.loc ⟨i,0⟩))
    (slot : Indexed.Slot m ⟨i,0⟩ b 0 .int .live (.num x)) :
    Eval p (guardExpr f) m (.num (if x ≤ f.hi then 1 else 0)) m := by
  refine Eval.binary (eval_read (Eval.var name) slot (by intro eq; cases eq))
    (y := f.hi) ?_ rfl rfl rfl ?_
  · rw [← Automatic.Site.literal_int (f.stop) (show Fits f.hi from upper)]
    exact Eval.lit
  change Except.ok (m,boolean (x ≤ f.hi)) = _
  simp [boolean]

def spent (n : Nat) : Nat → List Int → Int → Nat
  | 0, _, _ => 0
  | r+1, xs, x => pushCost n xs + spent n r (Model.window n xs x) (x+1)

def rounds (lo hi : Int) := (hi + 1 - lo).toNat

end Theseus.Applications.Circular.Loops
