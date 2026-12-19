import Theseus.Logic.IndexedRules
import Theseus.Logic.ReturnRules

/-! Call-free expression and statement rules for typed indexing and integer locals. -/

namespace Theseus.Logic.Indexed

variable {p : Program} {m : Memory} {a : Addr} {b : Block} {g j : Nat}
  {w : Value} {info : Info} {l r : Expr}

/-- The slot at a nonnegative offset supplies storage and the bound. The
array is scalar, so there is no second indirection to a class element. -/
theorem eval_index {t : Ty} (ptr : Eval p l m (.ptr a) m) (idx : Eval p r m (.num j) m)
    (cell : Slot m ⟨a.block, a.index + j⟩ b g t .live w)
    (scalar : b.elements = none) :
    Eval p (.binary info "[]" l r) m (.loc ⟨a.block, a.index + j⟩) m := by
  let d : Addr := ⟨a.block, a.index + j⟩
  have ne : (a == Addr.null) = false := by
    change (a.block == 0 && a.index == 0) = false
    simp [show a.block ≠ 0 from cell.nz]
  have storage : m.storageAt a = .ok b := by
    simp [Memory.storageAt, show a.block ≠ 0 from cell.nz,
      show m.blocks[a.block]? = some (some b) from cell.present]
  have off : m.offset (.ptr a) j = .ok (.ptr d) := by
    have lt : a.index + j < b.size := cell.bound
    have hi : ¬ (a.index : Int) + j > (b.size : Int) := by omega
    have lo : ¬ (a.index : Int) + j < 0 := by omega
    simp [Memory.offset, ne, storage, Bind.bind, Except.bind, hi, lo, d]
    rfl
  have designate : m.designate (.ptr d) = .ok (.loc d) := by
    have access : m.element d = .ok b := cell.element
    simp [Memory.designate, access, cell.ty, Memory.deref, scalar, Bind.bind, Except.bind]
    split <;> cases t <;> rfl
  have ok : binaryOp m info.ty "[]" (.ptr a) (.num j) = .ok (m, .loc d) := by
    simp [binaryOp, show isAssign "[]" = false by rfl, binaryValue, off, designate,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  intro k vs
  refine To.step (u := .live (.eval l :: .eval r :: .binary info "[]" false :: k) vs m) rfl rfl ?_
  refine (ptr _ _).trans ((idx _ _).trans (Segment.one ?_ rfl))
  change [applyBinary info "[]" false k (.num j :: .ptr a :: vs) m] = _
  simp [applyBinary, operands, ok, d]

theorem eval_subscript (ptr : Eval p l m (.ptr a) m) (idx : Eval p r m (.num j) m)
    (cell : Slot m ⟨a.block, a.index + j⟩ b g .int .live w)
    (scalar : b.elements = none) :
    Eval p (.binary info "[]" l r) m (.loc ⟨a.block, a.index + j⟩) m :=
  eval_index ptr idx cell scalar

theorem exec_decl_cast {mid out : Memory} {id cast : String} {v : Value}
    (reserve : m.reserveLocal ⟨id,.int,false⟩ = .ok (mid,a))
    (read : Eval p (.cast info cast l) mid v mid) (init : mid.initScalar a v = .ok out) :
    Exec p (.seq [.decl ⟨id,.int,false⟩ (.cast info cast l)]) m out := by
  intro k vs
  refine Arguments.seq.trans ?_
  refine To.step (u := .live (.eval (.cast info cast l) ::
    .initLocal info ⟨id,.int,false⟩ a :: k) vs mid) ?_ rfl ((read _ _).trans (Arguments.initInt init))
  change [startLocal ⟨id,.int,false⟩ (.cast info cast l) k vs m] = _
  simp [startLocal, arrayType, reserve, Expr.info]

end Theseus.Logic.Indexed
