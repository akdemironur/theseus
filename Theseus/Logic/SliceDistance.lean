import Theseus.Logic.Slice
import Theseus.Logic.GuardLocal

/-! Pointer differences and address recovery for direct scalar slices.
Subtraction permits one-past pointers. Indirection below needs a strict
bound. The signed LP64 bound is part of the subtraction rule. -/
namespace Theseus.Logic
open Indexed

variable {p : Program} {a : Addr} {m out : Memory} {i j n : Nat} {l r : Expr}
  {info : Info}

theorem Indexed.Range.distance (range : Range m a n) (left : i ≤ n) (right : j ≤ n)
    (fits : n < 2^63) :
    m.diff (.ptr (advance a i)) (.ptr (advance a j)) = .ok ((i : Int) - j) ∧
      -(2^63 : Int) ≤ (i : Int) - j ∧ (i : Int) - j < (2^63 : Int) := by
  obtain ⟨b,present,_,_,_⟩ := range.allocated
  refine ⟨?_,by omega,by omega⟩
  have nz : (advance a i == Addr.null) = false := by
    change (a.block == 0 && a.index+i == 0) = false
    simp [range.nz]
  simp only [Memory.diff,nz]
  simp [Memory.storageAt,advance,range.nz,present,Bind.bind,Except.bind,
    Pure.pure,Except.pure]
  omega

theorem Eval.distance (range : Range m a n) (fits : n < 2^63) (ty : info.ty = .long)
    (plan : ∀ k vs, CoreLife.outgoing p (.live (.eval (.binary info "-" l r) :: k) vs m) =
      [.live (.eval l :: .eval r :: .binary info "-" false :: k) vs m,
       .live (.eval r :: .eval l :: .binary info "-" true :: k) vs m])
    (left : Eval p l m (.ptr (advance a n)) m) (right : Eval p r m (.ptr a) m) :
    Eval p (.binary info "-" l r) m (.num n) m := by
  have diff := (range.distance (Nat.le_refl _) (Nat.zero_le _) fits).1
  simp only [advance_zero,Int.natCast_zero,Int.sub_zero] at diff
  have eq : binaryOp m .long "-" (.ptr (advance a n)) (.ptr a) = .ok (m,.num n) := by
    simp [binaryOp,show isAssign "-" = false from rfl,binaryValue,diff,Bind.bind,Except.bind,
      Pure.pure,Except.pure]
  refine Eval.both plan left right ?_ ?_
  · intro k vs
    change [applyBinary info "-" false k (.ptr a :: .ptr (advance a n) :: vs) m] = _
    simp [applyBinary,operands,ty,eq]
  · intro k vs
    change [applyBinary info "-" true k (.ptr (advance a n) :: .ptr a :: vs) m] = _
    simp [applyBinary,operands,ty,eq]

def Indexed.Range.direct (m : Memory) (a : Addr) : Prop :=
  ∀ b, m.blocks[a.block]? = some (some b) → b.arraySite = none

theorem Indexed.Range.direct.extend (direct : Range.direct m a) (range : Range m a n)
    (keep : ∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]?) : Range.direct out a := by
  obtain ⟨b,present,_⟩ := range.allocated
  intro c hc
  rw [keep _ (Array.getElem?_eq_some_iff.mp present).choose] at hc
  exact direct c hc

theorem Eval.address_deref {site loc : String}
    (range : Range m a n) (direct : Range.direct m a) (positive : 0 < n)
    (ptr : Eval p l m (.ptr a) m) :
    Eval p (.unary ⟨.ptr .int,.prvalue,site⟩ "&" false
      (.unary ⟨.int,.lvalue,loc⟩ "*" false l)) m (.ptr a) m := by
  obtain ⟨b,present,ty,el,bound⟩ := range.allocated
  have elem : m.element a = .ok b := by
    simp [Memory.element,Memory.storageAt,range.nz,present,show a.index < b.size by omega]
  have designate : m.designate (.ptr a) = .ok (.loc a) := by
    simp [Memory.designate,elem,ty,Memory.deref,el,Bind.bind,Except.bind]
    rfl
  have address : m.address (.loc a) = .ok (.ptr a) := by
    simp [Memory.address,elem,direct b present,Bind.bind,Except.bind,Pure.pure,Except.pure]
  intro k vs
  let i : Info := ⟨.ptr .int,.prvalue,site⟩
  let e := Expr.unary ⟨.int,.lvalue,loc⟩ "*" false l
  refine To.step (u := .live (.eval e :: .unary i "&" false :: k) vs m) rfl rfl ?_
  refine (Eval.dereference ptr designate _ _).trans (Segment.one ?_ rfl)
  change [applyUnary i "&" false k (.loc a :: vs) m] = _
  simp [applyUnary,unaryOp,i,pop,checked,address,Bind.bind,Except.bind,Pure.pure,Except.pure]

end Theseus.Logic
