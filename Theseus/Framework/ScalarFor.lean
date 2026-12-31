import Theseus.Framework.ScalarRead
import Theseus.Logic.Compound

namespace Theseus.Framework.Buffer.Scalar
open Logic Logic.Indexed

variable {p : Program} {c : View} {ρ : Env} {n : Nat}
  {Q : Env → Nat → Prop} {ss : List Stmt}

/-- A statement discards the old value of a postfix increment. Expressions
    that use this value need a separate rule. -/
theorem Run.postIncrease {i h : Info} {id : String} {d : Binding} {x : Int}
    (hit : resolve ρ id = some d)
    (ty : d.ty = .int) (old : d.val = some (.num x)) (result : i.ty = .int)
    (room : Fits (x+1))
    (rest : Run p c (assign ρ d.pos (.num (x+1))) n ss Q) :
    Run p c ρ n (.eval (.unary i "++" true (.var h id)) :: ss) Q :=
  Run.prepend (fun _ f => f.modify hit ty old fun loc slot =>
    Exec.discard (Eval.inc (post := true) loc result slot.modifiable
      (slot.load (by intro h; cases h)) room (slot.write _))) rest

/-- The right operand is a pure read. Checked addition must fit before
    updating the resolved private slot. -/
theorem Run.addAssign {i h : Info} {id : String} {d : Binding} {x y : Int} {e : Expr}
    (hit : resolve ρ id = some d)
    (ty : d.ty = .int) (old : d.val = some (.num x)) (result : i.ty = .int)
    (rhs : Reads p c ρ e (.num y)) (room : Fits (x+y))
    (rest : Run p c (assign ρ d.pos (.num (x+y))) n ss Q) :
    Run p c ρ n (.eval (.binary i "+=" (.var h id) e) :: ss) Q :=
  Run.prepend (fun _ f => f.modify hit ty old fun loc slot =>
    Exec.discard (eval_increase result (rhs.eval f) loc (ty ▸ slot) room)) rest

/-- A sliding window evicts the outgoing value before adding the next.
    Check the intermediate subtraction even if the next sum fits. -/
theorem Run.subAssign {i h : Info} {id : String} {d : Binding} {x y : Int} {e : Expr}
    (hit : resolve ρ id = some d)
    (ty : d.ty = .int) (old : d.val = some (.num x)) (result : i.ty = .int)
    (rhs : Reads p c ρ e (.num y)) (room : Fits (x-y))
    (rest : Run p c (assign ρ d.pos (.num (x-y))) n ss Q) :
    Run p c ρ n (.eval (.binary i "-=" (.var h id) e) :: ss) Q :=
  Run.prepend (fun _ f => f.modify hit ty old fun loc slot =>
    Exec.discard (eval_subtract result (rhs.eval f) loc (ty ▸ slot) room)) rest

theorem mulFits {x y : Int} (h : Fits (x*y)) :
    integerOp .int "*" x y = .ok (.num (x*y)) := arithmetic_int h

/-- Checked multiplication into a local. First compute the operand,
    then load, multiply and write the designated slot. -/
private theorem evalMulAssign {m : Memory} {a : Addr} {b : Block} {i : Info}
    {l r : Expr} {x y : Int} (ty : i.ty = .int)
    (rhs : Eval p r m (.num y) m) (lhs : Eval p l m (.loc a) m)
    (slot : Slot m a b 0 .int .live (.num x)) (fits : Fits (x*y)) :
    Eval p (.binary i "*=" l r) m (.loc a) (put m a b (.num (x*y))) := by
  intro k vs
  refine To.step (u := .live (.eval r :: .eval l :: .binary i "*=" true :: k) vs m) rfl rfl ?_
  refine (rhs _ _).trans ((lhs _ _).trans (Segment.one ?_ rfl))
  change [applyBinary i "*=" true k (.loc a :: .num y :: vs) m] = _
  have ok : binaryOp m i.ty "*=" (.loc a) (.num y) = .ok (put m a b (.num (x*y)),.loc a) := by
    rw [ty]
    simp [binaryOp, show isAssign "*=" = true by rfl, slot.modifiable, slot.load (by simp),
      show ("*=".dropEnd 1).copy = "*" by decide +kernel, binaryValue, mulFits fits,
      slot.write, Bind.bind, Except.bind, Pure.pure, Except.pure]
  simp [applyBinary, operands, ok]

theorem Run.mulAssign {i h : Info} {id : String} {d : Binding} {x y : Int} {e : Expr}
    (hit : resolve ρ id = some d)
    (ty : d.ty = .int) (old : d.val = some (.num x)) (result : i.ty = .int)
    (rhs : Reads p c ρ e (.num y)) (room : Fits (x*y))
    (rest : Run p c (assign ρ d.pos (.num (x*y))) n ss Q) :
    Run p c ρ n (.eval (.binary i "*=" (.var h id) e) :: ss) Q :=
  Run.prepend (fun _ f => f.modify hit ty old fun loc slot =>
    Exec.discard (evalMulAssign result (rhs.eval f) loc (ty ▸ slot) room)) rest

/-- The body finishes in its own scope. The machine then executes the
    increment before the next test. The rank must decrease across the
    two executions together, including on every branch of the body. -/
theorem Run.forLoop {α : Type} {test : Expr} {step incr : Stmt}
    (ann : Loop α) (start : α) (initial : ann.valid start)
    (locals : ρ = fill (ann.locals start) ρ) (cost : n = ann.slots start)
    (guard : ∀ s, ann.valid s → Reads p c (fill (ann.locals s) ρ)
      test (boolean (decide (0 < ann.rank s))))
    (body : ∀ s, ann.valid s → 0 < ann.rank s →
      Run p c (fill (ann.locals s) ρ) (ann.slots s) [step]
        (fun inner slots => Run p c inner slots [incr] fun ρ' t =>
          ∃ u, ann.valid u ∧ ann.rank u < ann.rank s ∧
          ρ' = fill (ann.locals u) ρ ∧ t = ann.slots u))
    (exit : ∀ s, ann.valid s → ann.rank s = 0 →
      Run p c (fill (ann.locals s) ρ) (ann.slots s) ss Q) :
    Run p c ρ n (.loop test step incr true :: ss) Q := by
  intro cur k vs f
  let tail := ss.map Instr.exec ++ k
  have go (r : Nat) (s : α) (cur : Memory) (rank : ann.rank s = r) (valid : ann.valid s)
      (frame : StateAt c cur (ann.slots s) (fill (ann.locals s) ρ)) :
      ∃ out ρ' t, Q ρ' t ∧ StateAt c out t ρ' ∧
        To p (.live (loopTest test step incr ++ tail) vs cur) (.live k vs out) := by
    induction r using Nat.strongRecOn generalizing s cur with
    | ind r ih =>
      have check := (guard s valid).eval frame
      cases r with
      | zero =>
        obtain ⟨_,_,_,q,g,path⟩ := exit s valid rank cur k vs frame
        rw [rank] at check
        refine ⟨_,_,_,q,g,(check _ _).trans ?_⟩
        exact (To.choose (b := false) rfl).trans path
      | succ r =>
        obtain ⟨mid,_,_,update,g,path⟩ :=
          body s valid (by omega) cur (.again test step incr :: tail) vs frame
        obtain ⟨next,_,_,⟨u,v,lt,rfl,rfl⟩,advanced,incPath⟩ :=
          update mid (loopTest test step incr ++ tail) vs g
        obtain ⟨_,_,_,q,g',rest⟩ := ih _ (by omega : ann.rank u < r+1) u next rfl v advanced
        rw [rank] at check
        refine ⟨_,_,_,q,g',(check _ _).trans ?_⟩
        refine (To.choose (b := true) rfl).trans (path.trans ?_)
        refine To.step (u := .live (.exec incr :: (loopTest test step incr ++ tail)) vs mid)
          rfl rfl ?_
        exact incPath.trans rest
  rw [locals,cost] at f
  obtain ⟨_,_,_,q,g,path⟩ := go _ start cur rfl initial f
  exact ⟨_,_,_,q,g,To.step rfl rfl path⟩

end Theseus.Framework.Buffer.Scalar
