import Theseus.Logic.Rules

/-! Compare pointers to complete objects at their bases. Resolve byte
positions at each root, excluding the unrelated one-past case. -/

namespace Theseus.Memory
theorem relative_roots (m : Memory) {i j : Nat} (diff : i ≠ j) {b c : Block}
    (left : m.blocks[i]? = some (some b)) (right : m.blocks[j]? = some (some c))
    (lb : b.position = none) (rc : c.position = none)
    (ld : b.derivedRoot = none) (rd : c.derivedRoot = none)
    {ty : Ty} (tb : b.ty = some ty) (tc : c.ty = some ty) :
    m.relative ⟨i,0⟩ ⟨j,0⟩ = none := by
  simp only [relative,beq_eq_false_iff_ne.mpr diff, Bool.false_eq_true,↓reduceIte]
  conv => lhs; arg 1; whnf
  have h := (Array.getElem?_eq_some_iff.mp left).choose
  obtain ⟨n,size⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m.blocks.size ≠ 0)
  simp only [left]
  conv => lhs; arg 1; arg 1; rw [size]; whnf
  simp [left,ld,lb,tb]
  intro x y atRight
  conv at atRight => lhs; whnf
  simp only [right] at atRight
  conv at atRight => lhs; arg 1; rw [size]; whnf
  simp [right,rd,rc,tc] at atRight
  obtain ⟨rfl,rfl⟩ := atRight
  simp [diff,guard]

end Theseus.Memory

namespace Theseus.Library
open Logic CoreLife

structure Root (m : Memory) (j : Nat) (t : Ty) : Prop where
  storage : ∃ b, m.blocks[j]? = some (some b) ∧ b.position = none ∧
    b.derivedRoot = none ∧ b.ty = some t ∧ 0 < b.size

variable {p : Program} {m : Memory} {x y : Nat} {t : Ty} {l r : Expr} {i : Info}

theorem Root.specified (a : Root m x t) (b : Root m y t) :
    m.unspecifiedEq ⟨x,0⟩ ⟨y,0⟩ = false := by
  obtain ⟨_,left,lp,_,_,lx⟩ := a.storage
  obtain ⟨_,right,rp,_,_,ly⟩ := b.storage
  simp [Memory.unspecifiedEq,Memory.completeExtent,left,right,lp,rp,lx,ly,
    Ne.symm (Nat.ne_of_gt lx),Ne.symm (Nat.ne_of_gt ly)]

theorem Root.compare (a : Root m x t) (b : Root m y t) :
    binaryOp m .bool "!=" (.ptr ⟨x,0⟩) (.ptr ⟨y,0⟩) = .ok (m,boolean (x != y)) := by
  obtain ⟨_,left,lp,ld,lt,lx⟩ := a.storage
  obtain ⟨_,right,rp,rd,rt,ly⟩ := b.storage
  by_cases eq : x = y
  · subst y
    simp [binaryOp,show isAssign "!=" = false by rfl,binaryValue,Memory.relative_self,
      comparison,Bind.bind,Except.bind,Pure.pure,Except.pure]
  · have relative := m.relative_roots eq left right lp rp ld rd lt rt
    have fixed : m.uncertainBaseLayout ⟨x,0⟩ ⟨y,0⟩ = false := by
      simp [Memory.uncertainBaseLayout,left,right,Ne.symm (Nat.ne_of_gt lx),Ne.symm (Nat.ne_of_gt ly)]
    simp [binaryOp,show isAssign "!=" = false by rfl,binaryValue,relative,fixed,bne_iff_ne.mpr eq,
      Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem Root.eval_ne (a : Root m x t) (b : Root m y t) (ty : i.ty = .bool)
    (plan : ∀ k vs, outgoing p (.live (.eval (.binary i "!=" l r) :: k) vs m) =
      [.live (.eval l :: .eval r :: .binary i "!=" false :: k) vs m,
       .live (.eval r :: .eval l :: .binary i "!=" true :: k) vs m])
    (left : Eval p l m (.ptr ⟨x,0⟩) m) (right : Eval p r m (.ptr ⟨y,0⟩) m) :
    Eval p (.binary i "!=" l r) m (boolean (x != y)) m := by
  refine Eval.both plan left right ?_ ?_
  · intro k vs
    let s := applyBinary i "!=" false k (.ptr ⟨y,0⟩ :: .ptr ⟨x,0⟩ :: vs) m
    change [s] ++ (if true && m.unspecifiedEq ⟨y,0⟩ ⟨x,0⟩ then
      [.live k (boolean false :: vs) m] else []) = _
    simp [s,applyBinary,operands,ty,b.specified a,a.compare b]
  · intro k vs
    let s := applyBinary i "!=" true k (.ptr ⟨x,0⟩ :: .ptr ⟨y,0⟩ :: vs) m
    change [s] ++ (if true && m.unspecifiedEq ⟨x,0⟩ ⟨y,0⟩ then
      [.live k (boolean false :: vs) m] else []) = _
    simp [s,applyBinary,operands,ty,a.specified b,a.compare b]

end Theseus.Library
