import Theseus.Logic.Int

/-! Local control rules for a while loop with an explicit decreasing
variant.  The invariant may describe multiple memories at each variant;
each step has to cover all schedules. -/
namespace Theseus.Logic
variable {p : Program} {k : Code} {vs : Stack} {m out : Memory}

theorem To.whileRule {test : Expr} {body inc : Stmt} {n : Nat}
    (I : Nat → Memory → Prop)
    (zero : ∀ m, I 0 m →
      To p (.live (loopTest test body inc ++ k) vs m) (.live k vs out))
    (positive : ∀ r m, I (r+1) m →
      To p (.live (loopTest test body inc ++ k) vs m) (.live (loopBody test body inc ++ k) vs m))
    (preserve : ∀ r m, I (r+1) m → ∃ m', I r m' ∧
      To p (.live (loopBody test body inc ++ k) vs m)
        (.live (loopTest test body inc ++ k) vs m'))
    (h : I n m) :
    To p (.live (.exec (.loop test body inc true) :: k) vs m) (.live k vs out) := by
  refine To.step (u := .live (loopTest test body inc ++ k) vs m) rfl rfl ?_
  induction n generalizing m with
  | zero => exact zero m h
  | succ r ih =>
    obtain ⟨m', hn, step⟩ := preserve r m h
    exact (positive r m h).trans (step.trans (ih hn))

theorem To.choose {i : Info} {yes no : Code} {v : Value} {b : Bool}
    (h : truth v = .ok b) :
    To p (.live (.choose i yes no :: k) (v :: vs) m)
      (.live ((if b then yes else no) ++ k) vs m) := by
  refine Segment.one ?_ rfl
  change [selectCode i yes no k (v :: vs) m] = _
  simp [selectCode, h]

theorem To.decrement {i : Info} {a : Addr} {n : Int}
    (ty : i.ty = .int) (writable : m.modifiable (.loc a) = .ok ())
    (load : m.load (.loc a) = .ok (.num n))
    (bounds : 0 < n ∧ n ≤ 2147483647)
    (store : m.write (.loc a) (.num (n - 1)) = .ok out) :
    To p (.live (.unary i "--" false :: k) (.loc a :: vs) m)
      (.live k (.loc a :: vs) out) := by
  have checkedSub : arithmetic .int (n - 1) = .ok (.num (n - 1)) :=
    arithmetic_int (by unfold Fits; omega)
  refine Segment.one ?_ rfl
  change [applyUnary i "--" false k (.loc a :: vs) m] = _
  have countDown : binaryValue m .int "-" (.num n) (.num 1) = .ok (.num (n-1)) := checkedSub
  simp [applyUnary, pop, unaryOp, ty, checked, Bind.bind, Except.bind, writable, load,
    Pure.pure, Except.pure, countDown, store]

end Theseus.Logic
