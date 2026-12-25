import Theseus.Logic.Int

namespace Theseus.Logic
open CoreLife (outgoing)

/-- Stack-polymorphic expression rule for a normal exit. -/
def Eval (p : Program) (e : Expr) (m : Memory) (v : Value) (m' : Memory) : Prop :=
  ∀ (k : Code) (vs : Stack), To p (.live (.eval e :: k) vs m) (.live k (v :: vs) m')

def Exec (p : Program) (s : Stmt) (m m' : Memory) : Prop :=
  ∀ (k : Code) (vs : Stack), To p (.live (.exec s :: k) vs m) (.live k vs m')

variable {p : Program} {i : Info} {m m' m'' : Memory} {a : Addr} {v w : Value}
  {e l r : Expr} {x : String} {b : Block} {n : Int} {k : Code} {vs : Stack}

theorem Eval.lit : Eval p (.lit i n) m (literal i n) m :=
  fun _ _ => Segment.one rfl rfl

theorem Eval.var (hx : m.lookup x = .ok v) : Eval p (.var i x) m v m := by
  intro k vs
  refine Segment.one ?_ rfl
  change [readVar i x k vs m] = _
  simp [readVar, hx, Bind.bind, Except.bind, checked]
  rfl

theorem Eval.cast {c : String} (he : Eval p e m v m')
    (hc : c ≠ "MaterializeTemporaryExpr") (ok : castValue m' i.ty c v = .ok w) :
    Eval p (.cast i c e) m w m' := by
  intro k vs
  refine To.step (u := .live (.eval e :: .cast i c :: k) vs m) rfl rfl ?_
  refine (he _ _).trans (Segment.one ?_ rfl)
  change [applyCast i c k (v :: vs) m'] = _
  simp [applyCast, pop, hc, ok, Bind.bind, Except.bind, checked]
  rfl

theorem Eval.load (he : Eval p e m (.loc a) m') (h : HasInt m' a b n) :
    Eval p (.cast i "LValueToRValue" e) m (.num n) m' :=
  he.cast (by decide) h.load

/-- The operand plan premise excludes additional scalar regions and
call interleavings. It reduces on ordinary call-free source expressions. -/
theorem Eval.both {op : String} {z : Value}
    (plan : ∀ k vs, outgoing p (.live (.eval (.binary i op l r) :: k) vs m) =
      [.live (.eval l :: .eval r :: .binary i op false :: k) vs m,
       .live (.eval r :: .eval l :: .binary i op true :: k) vs m])
    (hl : Eval p l m v m) (hr : Eval p r m w m)
    (left : ∀ k vs, outgoing p (.live (.binary i op false :: k) (w :: v :: vs) m) =
      [.live k (z :: vs) m])
    (right : ∀ k vs, outgoing p (.live (.binary i op true :: k) (v :: w :: vs) m) =
      [.live k (z :: vs) m]) :
    Eval p (.binary i op l r) m z m := by
  intro k vs
  refine To.fork (plan k vs) rfl rfl ?_ ?_
  · exact (hl _ _).trans ((hr _ _).trans (Segment.one (left k vs) rfl))
  · exact (hr _ _).trans ((hl _ _).trans (Segment.one (right k vs) rfl))

theorem Eval.add {y : Int} (ty : i.ty = .int)
    (plan : ∀ k vs, outgoing p (.live (.eval (.binary i "+" l r) :: k) vs m) =
      [.live (.eval l :: .eval r :: .binary i "+" false :: k) vs m,
       .live (.eval r :: .eval l :: .binary i "+" true :: k) vs m])
    (hl : Eval p l m (.num n) m) (hr : Eval p r m (.num y) m)
    (fits : Fits (n+y)) : Eval p (.binary i "+" l r) m (.num (n+y)) m := by
  have ok : binaryOp m i.ty "+" (.num n) (.num y) = .ok (m,.num (n+y)) := by
    rw [ty]
    change (arithmetic .int (n+y)).bind (fun v => Except.ok (m,v)) = _
    rw [arithmetic_int fits]
    rfl
  refine both plan hl hr ?_ ?_
  · intro k vs
    change [applyBinary i "+" false k (.num y :: .num n :: vs) m] = _
    simp [applyBinary, operands, ok]
  · intro k vs
    change [applyBinary i "+" true k (.num n :: .num y :: vs) m] = _
    simp [applyBinary, operands, ok]

theorem Eval.assignAt (hr : Eval p r m v m') (hl : Eval p l m' (.loc a) m')
    (canWrite : m'.modifiable (.loc a) = .ok ()) (write : m'.write (.loc a) v = .ok m'') :
    Eval p (.binary i "=" l r) m (.loc a) m'' := by
  intro k vs
  refine To.step (u := .live (.eval r :: .eval l :: .binary i "=" true :: k) vs m) rfl rfl ?_
  refine (hr _ _).trans ((hl _ _).trans (Segment.one ?_ rfl))
  change [applyBinary i "=" true k (.loc a :: v :: vs) m'] = _
  simp [applyBinary, operands, binaryOp, show isAssign "=" = true by rfl, canWrite, write,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem Eval.assign {z : Int} (hr : Eval p r m (.num z) m') (hl : Eval p l m' (.loc a) m')
    (h : HasInt m' a b n) :
    Eval p (.binary i "=" l r) m (.loc a) (putInt m' a b z) :=
  hr.assignAt hl h.modifiable (h.write _)

theorem Exec.skip : Exec p .skip m m := fun _ _ => Segment.one rfl rfl

theorem Exec.discard (h : Eval p e m v m') : Exec p (.eval e) m m' := by
  intro k vs
  refine To.step (u := .live (.eval e :: .drop :: k) vs m) rfl rfl ?_
  exact (h _ _).trans (Segment.one rfl rfl)

theorem Exec.seq {s t : Stmt} (hs : Exec p s m m') (ht : Exec p t m' m'') :
    Exec p (.seq [s,t]) m m'' := by
  intro k vs
  refine To.step (u := .live (.exec s :: .exec t :: k) vs m) rfl rfl ?_
  exact (hs _ _).trans (ht _ _)

theorem To.ret (h : Eval p e m v m') :
    To p (.live (.exec (.ret (some e)) :: k) vs m)
      (.live (unwind .ret k) (v :: vs) m') := by
  refine To.step (u := .live (.eval e :: .jump .ret :: k) vs m) rfl rfl ?_
  exact (h _ _).trans (Segment.one rfl rfl)

theorem To.leave (noActions : m.actions = []) :
    To p (.live (.leave :: k) vs m) (.live k vs m.leave) := by
  refine To.step (u := .live (cleanupCode m ++ k) vs m) rfl rfl ?_
  simp only [cleanupCode, noActions, List.map_nil, List.nil_append, List.cons_append]
  exact Segment.one rfl rfl

end Theseus.Logic
