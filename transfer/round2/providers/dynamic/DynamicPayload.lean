import DynamicAccess

noncomputable section
namespace Transfer.Dynamic
open Theseus Logic Logic.Indexed Framework Framework.Automatic Library Library.Method Library.OneField

variable {p : Program} {m : Memory} {a : Item} {x y : Int} {j : Nat}
  {e rhs : Expr} {i u : Info}

abbrev IntegerAt (m : Memory) (j : Nat) (y : Int) :=
  Slot m ⟨j,0⟩ (Fresh.scalar y) 0 .int .live (.num y)

theorem pointerOf (old : a.model = some (j,y)) : ptr a = .ptr ⟨j,0⟩ := by
  simp [ptr,point,old,baseAddress]

theorem innerCell (h : Ready m a) (old : a.model = some (j,y)) (x : Int) :
    IntegerAt (localBody m a x).enter j y := by
  have cell : IntegerAt (localBody m a x) j y := Library.Method.slot (h.payloadSlot old)
  exact cell.transport rfl cell.runtime

theorem nestedCell (h : Ready m a) (old : a.model = some (j,y)) (x : Int) :
    IntegerAt (localBody m a x).enter.enter j y :=
  (innerCell h old x).transport rfl (innerCell h old x).runtime

theorem target (cell : IntegerAt m j y) :
    m.designate (.ptr ⟨j,0⟩) = .ok (.loc ⟨j,0⟩) := by
  simp only [Memory.designate,Memory.deref,cell.element,Bind.bind,Except.bind]
  rfl

theorem readThrough (cell : IntegerAt m j y)
    (read : Eval p e m (.ptr ⟨j,0⟩) m) :
    Eval p (.cast i "LValueToRValue" (.unary u "*" false e)) m (.num y) m :=
  eval_read (Eval.dereference read (target cell)) cell (by intro eq; cases eq)

theorem writeThrough (cell : IntegerAt m j y)
    (read : Eval p e m (.ptr ⟨j,0⟩) m) (arg : Eval p rhs m (.num x) m) :
    Exec p (.eval (.binary i "=" (.unary u "*" false e) rhs)) m
      (put m ⟨j,0⟩ (Fresh.scalar y) (.num x)) :=
  Exec.discard (eval_assign arg (Eval.dereference read (target cell)) cell)

theorem atCell (h : Ready m a) (old : a.model = some (j,y)) (x : Int) :
    (localBody (overwrite m j y x) a x).enter.enter =
    put (localBody m a x).enter.enter ⟨j,0⟩ (Fresh.scalar y) (.num x) := by
  unfold overwrite localBody
  rw [← put_body (h.payloadSlot old)]
  rfl

end Transfer.Dynamic
