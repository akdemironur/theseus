import Theseus.Logic.Rules

namespace Theseus.Logic

variable {p : Program} {m mid out : Memory} {i : Info} {e : Expr} {x : Int} {a : Addr}

theorem Eval.inc {post : Bool} (h : Eval p e m (.loc a) mid)
    (ty : i.ty = .int) (writable : mid.modifiable (.loc a) = .ok ())
    (read : mid.load (.loc a) = .ok (.num x)) (bounded : Fits (x+1))
    (store : mid.write (.loc a) (.num (x+1)) = .ok out) :
    Eval p (.unary i "++" post e) m (if post then .num x else .loc a) out := by
  intro k vs
  refine To.step (u := .live (.eval e :: .unary i "++" post :: k) vs m) rfl rfl ?_
  refine (h _ _).trans (Segment.one ?_ rfl)
  change [applyUnary i "++" post k (.loc a :: vs) mid] = _
  have add : binaryValue mid .int "+" (.num x) (.num 1) = .ok (.num (x+1)) :=
    arithmetic_int bounded
  simp [applyUnary, pop, unaryOp, ty, checked, Bind.bind, Except.bind, writable, read,
    Pure.pure, Except.pure, add, store]

/-- Pre-increment updates the cell and returns the original glvalue. -/
theorem Eval.preinc (h : Eval p e m (.loc a) mid)
    (ty : i.ty = .int) (writable : mid.modifiable (.loc a) = .ok ())
    (read : mid.load (.loc a) = .ok (.num x)) (bounded : Fits (x+1))
    (store : mid.write (.loc a) (.num (x+1)) = .ok out) :
    Eval p (.unary i "++" false e) m (.loc a) out :=
  Eval.inc (post := false) h ty writable read bounded store

theorem Eval.dec {post : Bool} (h : Eval p e m (.loc a) mid)
    (ty : i.ty = .int) (writable : mid.modifiable (.loc a) = .ok ())
    (read : mid.load (.loc a) = .ok (.num x)) (bounded : Fits (x-1))
    (store : mid.write (.loc a) (.num (x-1)) = .ok out) :
    Eval p (.unary i "--" post e) m (if post then .num x else .loc a) out := by
  intro k vs
  refine To.step (u := .live (.eval e :: .unary i "--" post :: k) vs m) rfl rfl ?_
  refine (h _ _).trans (Segment.one ?_ rfl)
  change [applyUnary i "--" post k (.loc a :: vs) mid] = _
  have sub : binaryValue mid .int "-" (.num x) (.num 1) = .ok (.num (x-1)) :=
    arithmetic_int bounded
  simp [applyUnary, pop, unaryOp, ty, checked, Bind.bind, Except.bind, writable, read,
    Pure.pure, Except.pure, sub, store]

end Theseus.Logic
