import Theseus.Logic.Rules

/-! Read-only binary operations can use non-integer operands. In a store
with the reserved null block, a direct address of index zero compares
equal to nullptr exactly when the block number is zero. -/
namespace Theseus.Logic
open CoreLife

variable {p : Program} {m : Memory} {l r : Expr} {i : Info} {op : String} {a b : Addr} {z : Value} {j : Nat}

theorem Eval.pointer_compare
    (plan : ∀ k vs, outgoing p (.live (.eval (.binary i op l r) :: k) vs m) =
      [.live (.eval l :: .eval r :: .binary i op false :: k) vs m,
       .live (.eval r :: .eval l :: .binary i op true :: k) vs m])
    (left : Eval p l m (.ptr a) m) (right : Eval p r m (.ptr b) m)
    (ab : m.unspecifiedEq a b = false) (ba : m.unspecifiedEq b a = false)
    (compute : binaryOp m i.ty op (.ptr a) (.ptr b) = .ok (m,z)) :
    Eval p (.binary i op l r) m z m := by
  refine Eval.both plan left right ?_ ?_
  · intro k vs
    let s := applyBinary i op false k (.ptr b :: .ptr a :: vs) m
    change [s] ++ (if (op == "==" || op == "!=") && m.unspecifiedEq b a then
      [.live k (boolean (op == "==") :: vs) m] else []) = _
    simp [s,applyBinary,operands,ba,compute]
  · intro k vs
    let s := applyBinary i op true k (.ptr a :: .ptr b :: vs) m
    change [s] ++ (if (op == "==" || op == "!=") && m.unspecifiedEq a b then
      [.live k (boolean (op == "==") :: vs) m] else []) = _
    simp [s,applyBinary,operands,ab,compute]

theorem relative_null {a : Addr} (guarded : m.blocks[0]? = some none) (nz : a.block ≠ 0) :
    m.relative a .null = none := by
  simp [Memory.relative,Addr.null,nz]
  intro _ _ _ _ _ pos
  -- The second member lookup inspects the reserved null block first.
  conv at pos => lhs; whnf
  simp [guarded] at pos

theorem compare_null {j : Nat} (guarded : m.blocks[0]? = some none) :
    binaryOp m .bool "==" (.ptr ⟨j,0⟩) (.ptr .null) = .ok (m,boolean (j == 0)) ∧
    binaryOp m .bool "!=" (.ptr ⟨j,0⟩) (.ptr .null) = .ok (m,boolean (j != 0)) := by
  by_cases nz : j = 0
  · subst j; exact ⟨rfl,rfl⟩
  have uncertain : m.uncertainBaseLayout ⟨j,0⟩ .null = false := by
    simp [Memory.uncertainBaseLayout,Addr.null,guarded]
  have apart := relative_null (a := ⟨j,0⟩) guarded nz
  simp [binaryOp,isAssign,binaryValue,apart,uncertain,Bind.bind,Except.bind,Pure.pure,
    Except.pure,beq_eq_false_iff_ne.mpr nz,bne_iff_ne.mpr nz]

theorem null_specified (a : Addr) (guarded : m.blocks[0]? = some none) :
    m.unspecifiedEq a .null = false ∧ m.unspecifiedEq .null a = false := by
  simp [Memory.unspecifiedEq,Memory.completeExtent,Addr.null,guarded]

theorem Eval.null_eq (guarded : m.blocks[0]? = some none) (ty : i.ty = .bool)
    (plan : ∀ k vs, outgoing p (.live (.eval (.binary i "==" l r) :: k) vs m) =
      [.live (.eval l :: .eval r :: .binary i "==" false :: k) vs m,
       .live (.eval r :: .eval l :: .binary i "==" true :: k) vs m])
    (left : Eval p l m (.ptr ⟨j,0⟩) m) (right : Eval p r m (.ptr .null) m) :
    Eval p (.binary i "==" l r) m (boolean (j == 0)) m :=
  Eval.pointer_compare plan left right (null_specified _ guarded).1 (null_specified _ guarded).2
    (by rw [ty]; exact (compare_null guarded).1)

theorem Eval.null_ne (guarded : m.blocks[0]? = some none) (ty : i.ty = .bool)
    (plan : ∀ k vs, outgoing p (.live (.eval (.binary i "!=" l r) :: k) vs m) =
      [.live (.eval l :: .eval r :: .binary i "!=" false :: k) vs m,
       .live (.eval r :: .eval l :: .binary i "!=" true :: k) vs m])
    (left : Eval p l m (.ptr ⟨j,0⟩) m) (right : Eval p r m (.ptr .null) m) :
    Eval p (.binary i "!=" l r) m (boolean (j != 0)) m :=
  Eval.pointer_compare plan left right (null_specified _ guarded).1 (null_specified _ guarded).2
    (by rw [ty]; exact (compare_null guarded).2)

end Theseus.Logic
