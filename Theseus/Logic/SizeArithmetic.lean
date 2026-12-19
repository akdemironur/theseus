import Theseus.Logic.IndexedRules

/-! Arithmetic of size_t on the LP64 target, with explicit bounds
for computations intended to coincide with natural arithmetic. -/
namespace Theseus.Logic
open Indexed

variable {i : Info} {p : Program} {m mid : Memory} {a : Addr} {b : Block}
  {g n d : Nat} {e : Expr}

theorem arithmetic_ulong (h : n < 2^64) : arithmetic .ulong n = .ok (.num n) := by
  change (Except.ok (.num ((n : Int) % (2^64 : Int))) : Checked Value) = _
  rw [Int.emod_eq_of_lt (by omega) (by omega)]

theorem size_add (bound : n+d < 2^64) :
    binaryOp m .ulong "+" (.num n) (.num d) = .ok (m,.num (n+d : Nat)) := by
  change (arithmetic .ulong ((n : Int) + d)).bind (fun v => Except.ok (m,v)) = _
  rw [← Int.natCast_add,arithmetic_ulong bound]
  rfl

theorem size_sub (ge : d ≤ n) (bound : n < 2^64) :
    binaryOp m .ulong "-" (.num n) (.num d) = .ok (m,.num (n-d : Nat)) := by
  change (arithmetic .ulong ((n : Int) - d)).bind (fun v => Except.ok (m,v)) = _
  rw [← Int.natCast_sub ge,arithmetic_ulong (show n-d < 2^64 by omega)]
  rfl

theorem size_mod (pos : 0 < d) :
    binaryOp m .ulong "%" (.num n) (.num d) = .ok (m,.num (n%d : Nat)) := by
  have nz : ((d : Int) == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  simp [binaryOp,show isAssign "%" = false by rfl,binaryValue,integerOp,nz,
    arithmetic,show Ty.ulong.signed = false from rfl,Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg n),
    Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem Eval.size_inc (arg : Eval p e m (.loc a) mid)
    (ty : i.ty = .ulong) (slot : Slot mid a b g .ulong .live (.num n))
    (bound : n+1 < 2^64) :
    Eval p (.unary i "++" false e) m (.loc a) (put mid a b (.num (n+1 : Nat))) := by
  intro k vs
  refine To.step (u := .live (.eval e :: .unary i "++" false :: k) vs m) rfl rfl ?_
  refine (arg _ _).trans (Segment.one ?_ rfl)
  change [applyUnary i "++" false k (.loc a :: vs) mid] = _
  have add : binaryValue mid .ulong "+" (.num n) (.num 1) = .ok (.num (n+1 : Nat)) := by
    change arithmetic .ulong ((n : Int) + 1) = _
    rw [show (n : Int) + 1 = ↑(n+1 : Nat) by omega]
    exact arithmetic_ulong bound
  simp [applyUnary,pop,unaryOp,ty,checked,Bind.bind,Except.bind,slot.modifiable,
    slot.load (by intro eq; cases eq),Pure.pure,Except.pure,add,slot.write]

theorem Eval.size_dec (arg : Eval p e m (.loc a) mid)
    (ty : i.ty = .ulong) (slot : Slot mid a b g .ulong .live (.num n))
    (pos : 0 < n) (bound : n < 2^64) :
    Eval p (.unary i "--" false e) m (.loc a) (put mid a b (.num (n-1 : Nat))) := by
  intro k vs
  refine To.step (u := .live (.eval e :: .unary i "--" false :: k) vs m) rfl rfl ?_
  refine (arg _ _).trans (Segment.one ?_ rfl)
  change [applyUnary i "--" false k (.loc a :: vs) mid] = _
  have sub : binaryValue mid .ulong "-" (.num n) (.num 1) = .ok (.num (n-1 : Nat)) := by
    change arithmetic .ulong ((n : Int) - 1) = _
    rw [show (n : Int) - 1 = ↑(n-1 : Nat) by omega]
    exact arithmetic_ulong (by omega)
  simp [applyUnary,pop,unaryOp,ty,checked,Bind.bind,Except.bind,slot.modifiable,
    slot.load (by intro eq; cases eq),Pure.pure,Except.pure,sub,slot.write]

/-- The scalar rules require their bounds. At the endpoint, unsigned
addition wraps and a zero divisor produces a fault. -/
theorem size_wrap (m : Memory) :
    binaryOp m .ulong "+" (.num (2^64-1)) (.num 1) = .ok (m,.num 0) := rfl

theorem size_mod_zero (m : Memory) (x : Nat) :
    binaryOp m .ulong "%" (.num x) (.num 0) =
      .error (.ub "division or remainder by zero") := rfl

end Theseus.Logic
