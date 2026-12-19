import Theseus.Library.Reverse.ClientArray
import Theseus.Library.Reverse.Contract
import Theseus.Logic.Subscript

/-! Access rules for a borrowed int array, including a pointer to an empty
suffix. The caller sees the public call contract and no implementation. -/
namespace Theseus.Library.Reverse.Client
open Logic Logic.Indexed
abbrev Position := Nat → Nat → String

def atom (pos : String) (x : Int) := Expr.lit ⟨.int, .prvalue, pos⟩ x

def decay (id pos : String) (n : Nat) :=
  Expr.cast ⟨.ptr .int, .prvalue, pos⟩ "ArrayToPointerDecay"
    (.var ⟨.array .int n, .lvalue, pos⟩ id)

def offset (id pos idx : String) (n i : Nat) :=
  Expr.binary ⟨.ptr .int, .prvalue, pos⟩ "+" (decay id pos n) (atom idx i)

def read (id pos idx : String) (n i : Nat) :=
  Expr.cast ⟨.int, .prvalue, pos⟩ "LValueToRValue"
    (.binary ⟨.int, .lvalue, pos⟩ "[]" (decay id pos n) (atom idx i))

def call (id fn : String) (l : Position) (row n start count : Nat) :=
  Stmt.eval (.call ⟨.void, .prvalue, l row 3⟩ fn
    [offset id (l row 11) (l row 15) n start, atom (l row 18) count])

structure Buffer (m : Memory) (id : String) (j n : Nat) : Prop where
  nz : j ≠ 0
  pos : 0 < n
  name : m.lookup id = .ok (.loc ⟨j,0⟩)
  block : ∃ b, m.blocks[j]? = some (some b) ∧ b.ty = some .int ∧
    b.size = n ∧ b.elements = none ∧ b.arraySite = none
  runtime : m.constantFloor = none

variable {p : Program} {m out : Memory} {id pos idx : String} {j n i g count : Nat}
  {b : Block} {x : Int} {l : Position} {lhs rhs : Expr} {e : Stmt}

theorem Buffer.restored (h : Buffer m id j n) (r : Restored m out ⟨j,i⟩ count) :
    Buffer out id j n := by
  obtain ⟨b,hb,ty,len,els,site⟩ := h.block
  obtain ⟨cells,changed⟩ := r.buffer b hb
  refine ⟨h.nz,h.pos,?_,⟨_,changed,ty,len,els,site⟩,?_⟩
  · simpa [Memory.lookup,r.scopes] using h.name
  · simpa [Memory.constantFloor,r.scopes] using h.runtime

theorem Buffer.range (h : Buffer m id j n) (bound : i + count ≤ n) :
    Range m ⟨j,i⟩ count := by
  obtain ⟨b,hb,ty,len,els,_⟩ := h.block
  exact ⟨h.nz,⟨b,hb,ty,els,by simpa [len]⟩,h.runtime⟩

theorem eval_atom (fits : Fits x) : Eval p (atom pos x) m (.num x) m := by
  rw [← Automatic.Site.literal_int pos fits]
  exact .lit

theorem Buffer.eval_decay (h : Buffer m id j n) :
    Eval p (decay id pos n) m (.ptr ⟨j,0⟩) m := by
  obtain ⟨b,hb,_,len,_,site⟩ := h.block
  refine Eval.cast (Eval.var h.name) (by decide) ?_
  change m.address (.loc ⟨j,0⟩) = _
  simp [Memory.address,Memory.element,Memory.storageAt,h.nz,hb,len,h.pos,site,
    Bind.bind,Except.bind,Pure.pure,Except.pure]

/-- Addition of a nonnegative index is valid up to and including the
one-past pointer. This applies equally to a decayed array and a pointer
loaded from a local variable. -/
theorem eval_plus {ptr vr : Info} {cast : String}
    (base : Eval p (.cast ptr cast (.var vr id)) m (.ptr ⟨j,0⟩) m)
    (r : Range m ⟨j,0⟩ n) (bound : i ≤ n) (fits : i ≤ 2147483647) :
    Eval p (.binary ⟨.ptr .int,.prvalue,pos⟩ "+" (.cast ptr cast (.var vr id)) (atom idx i)) m (.ptr ⟨j,i⟩) m := by
  have off : m.offset (.ptr ⟨j,0⟩) i = .ok (.ptr ⟨j,i⟩) := by
    simpa [advance] using r.offset bound
  have add : binaryOp m (.ptr .int) "+" (.ptr ⟨j,0⟩) (.num i) = .ok (m,.ptr ⟨j,i⟩) := by
    simp [binaryOp, show isAssign "+" = false by rfl, binaryValue, off,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  refine Eval.both (fun _ _ => rfl) base
    (eval_atom (by unfold Fits; omega)) ?_ ?_
  · intro k vs
    change [applyBinary ⟨.ptr .int,.prvalue,pos⟩ "+" false k
      (.num i :: .ptr ⟨j,0⟩ :: vs) m] = _
    simp [applyBinary,operands,add]
  · intro k vs
    change [applyBinary ⟨.ptr .int,.prvalue,pos⟩ "+" true k
      (.ptr ⟨j,0⟩ :: .num i :: vs) m] = _
    simp [applyBinary,operands,add]

theorem Buffer.eval_offset (h : Buffer m id j n) (bound : i ≤ n) (fits : i ≤ 2147483647) :
    Eval p (offset id pos idx n i) m (.ptr ⟨j,i⟩) m := by
  exact eval_plus h.eval_decay (h.range (by simp)) bound fits

theorem Buffer.eval_read (h : Buffer m id j n) (fits : i ≤ 2147483647)
    (cell : Slot m ⟨j,i⟩ b g .int .live (.num x)) :
    Eval p (read id pos idx n i) m (.num x) m := by
  obtain ⟨b',hb,_,_,els,_⟩ := h.block
  cases Option.some.inj (Option.some.inj (hb.symm.trans cell.present))
  have c : Slot m ⟨j,0+i⟩ b g .int .live (.num x) := by simpa using cell
  have sub := eval_subscript (p := p) (info := ⟨.int,.lvalue,pos⟩)
    (h.eval_decay (pos := pos)) (eval_atom (x := ↑i) (pos := idx) (by unfold Fits; omega)) c els
  simp only [Nat.zero_add] at sub
  exact Indexed.eval_read sub cell (by intro eq; cases eq)

theorem Buffer.neq_false {lit op : String} (h : Buffer m id j n) (fits : i ≤ 2147483647)
    (refFits : Fits x) (cell : Slot m ⟨j,i⟩ b g .int .live (.num x)) :
    Eval p (.binary ⟨.bool,.prvalue,op⟩ "!=" (read id pos idx n i) (atom lit x))
      m (.num 0) m := by
  refine Eval.binary (h.eval_read fits cell) (eval_atom refFits) rfl rfl rfl ?_
  have same : comparison "!=" x x = .ok (.num 0) := by simp [comparison, boolean]
  simp [binaryOp, show isAssign "!=" = false by rfl, binaryValue, integerOp, same,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem skip_failure (test : Eval p lhs m (.num 0) m) :
    Exec p (.branch lhs e .skip) m m := by
  intro k vs
  refine To.step (u := .live (.eval lhs :: .choose lhs.info [.exec e] [.exec .skip] :: k) vs m)
    rfl rfl ?_
  exact (test _ _).trans (To.step rfl rfl (Exec.skip k vs))

theorem both_false {info : Info} (left : Eval p lhs m (.num 0) m)
    (right : Eval p rhs m (.num 0) m) :
    Eval p (.binary info "||" lhs rhs) m (.num 0) m := by
  intro k vs
  refine To.step (u := .live (.eval lhs ::
    .choose info [.push (.num 1)] [.eval rhs] :: k) vs m) rfl rfl ?_
  exact (left _ _).trans (To.step rfl rfl (right k vs))

end Theseus.Library.Reverse.Client
