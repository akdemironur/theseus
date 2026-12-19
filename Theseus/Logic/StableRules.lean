import Theseus.Logic.Stable
import Theseus.Logic.Changes
import Theseus.Logic.PointerTest

/-! Expression and statement rules which also establish step-by-step
preservation of the dynamic allocation inventory. -/
namespace Theseus.Logic
open CoreLife (outgoing)
open Indexed

theorem Indexed.Changes.inventory {m out : Memory} {n : Nat} {W : Nat → Prop}
    (h : Changes m out n W) : SameInventory m out := by
  intro j
  cases hj : m.blocks[j]? with
  | none =>
    have lo := Array.getElem?_eq_none_iff.mp hj
    rcases Nat.lt_or_ge j out.blocks.size with hi|hi
    · simp [AllocationTrace.token,hj,h.retired j lo hi]
    · simp [AllocationTrace.token,hj,Array.getElem?_eq_none hi]
  | some old =>
    cases old with
    | none => simp [AllocationTrace.token,hj,h.dead j hj]
    | some b =>
      obtain ⟨_,eq⟩ := h.shape j b hj
      simp only [AllocationTrace.token,hj,eq]
      rfl

namespace Stable

/-- Stack-polymorphic expression rule for a normal exit. -/
def Eval (p : Program) (e : Expr) (m : Memory) (v : Value) (m' : Memory) : Prop :=
  ∀ (k : Code) (vs : Stack), Stable p (.live (.eval e :: k) vs m) (.live k (v :: vs) m')

def Exec (p : Program) (s : Stmt) (m m' : Memory) : Prop :=
  ∀ (k : Code) (vs : Stack), Stable p (.live (.exec s :: k) vs m) (.live k vs m')

variable {p : Program} {i : Info} {m m' : Memory} {a : Addr} {v w : Value}
  {e l r : Expr} {x : String} {b : Block} {n : Int} {k : Code} {vs : Stack}

theorem Eval.plain (h : Eval p e m v m') : Logic.Eval p e m v m' :=
  fun k vs => (h k vs).to

theorem Exec.plain {s : Stmt} (h : Exec p s m m') : Logic.Exec p s m m' :=
  fun k vs => (h k vs).to

theorem Eval.lit : Eval p (.lit i n) m (literal i n) m :=
  fun _ _ => one rfl rfl .refl

theorem Eval.var (hx : m.lookup x = .ok v) : Eval p (.var i x) m v m := by
  intro k vs
  refine one ?_ rfl .refl
  change [readVar i x k vs m] = _
  simp [readVar, hx, Bind.bind, Except.bind, checked]
  rfl

theorem Eval.cast {c : String} (he : Eval p e m v m')
    (hc : c ≠ "MaterializeTemporaryExpr") (ok : castValue m' i.ty c v = .ok w) :
    Eval p (.cast i c e) m w m' := by
  intro k vs
  refine step (rest := .eval e :: .cast i c :: k) (ws := vs) rfl rfl ?_
  refine (he _ _).trans (one ?_ rfl .refl)
  change [applyCast i c k (v :: vs) m'] = _
  simp [applyCast, pop, hc, ok, Bind.bind, Except.bind, checked]
  rfl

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
  refine fork (plan k vs) rfl rfl ?_ ?_
  · exact (hl _ _).trans ((hr _ _).trans (one (left k vs) rfl .refl))
  · exact (hr _ _).trans ((hl _ _).trans (one (right k vs) rfl .refl))

theorem Exec.skip : Exec p .skip m m := fun _ _ => one rfl rfl .refl

theorem Exec.discard (h : Eval p e m v m') : Exec p (.eval e) m m' := by
  intro k vs
  refine step (rest := .eval e :: .drop :: k) (ws := vs) rfl rfl ?_
  exact (h _ _).trans (one rfl rfl .refl)

variable {mid : Memory} {id : String} {g : Nat} {t : Ty} {j : Nat} {op : String} {z : Value}

theorem Eval.member (base : Eval p e m v mid) (field : mid.member v id = .ok w) :
    Eval p (.member i e id) m w mid := by
  intro k vs
  refine step (rest := .eval e :: .field i id :: k) (ws := vs) rfl rfl ?_
  refine (base _ _).trans (one ?_ rfl .refl)
  change [readField i id k (v :: vs) mid] = _
  simp [readField, pop, checked, field, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem Eval.dereference (ptr : Eval p e m v mid) (designate : mid.designate v = .ok w) :
    Eval p (.unary i "*" false e) m w mid := by
  intro k vs
  refine step (rest := .eval e :: .unary i "*" false :: k) (ws := vs) rfl rfl ?_
  refine (ptr _ _).trans (one ?_ rfl .refl)
  change [applyUnary i "*" false k (v :: vs) mid] = _
  simp [applyUnary, unaryOp, pop, checked, designate, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem eval_read (e : Eval p l m (.loc a) m) (h : Slot m a b g t .live w)
    (readable : w ≠ .uninit) : Eval p (.cast i "LValueToRValue" l) m w m :=
  e.cast (by decide) (h.load readable)

theorem eval_assign (hr : Eval p r m v m) (hl : Eval p l m (.loc a) m)
    (h : Slot m a b g t .live w) : Eval p (.binary i "=" l r) m (.loc a) (put m a b v) := by
  intro k vs
  refine step (rest := .eval r :: .eval l :: .binary i "=" true :: k) (ws := vs) rfl rfl ?_
  refine (hr _ _).trans ((hl _ _).trans (one ?_ rfl (Changes.write (W := fun _ => True) h v trivial).inventory))
  change [applyBinary i "=" true k (.loc a :: v :: vs) m] = _
  have ok : binaryOp m i.ty "=" (.loc a) v = .ok (put m a b v, .loc a) := by
    simp [binaryOp, show isAssign "=" = true by rfl, h.modifiable, h.write,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  simp [applyBinary, operands, ok]

theorem Eval.pointer_compare {b : Addr}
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

theorem Eval.null_ne (guarded : m.blocks[0]? = some none) (ty : i.ty = .bool)
    (plan : ∀ k vs, outgoing p (.live (.eval (.binary i "!=" l r) :: k) vs m) =
      [.live (.eval l :: .eval r :: .binary i "!=" false :: k) vs m,
       .live (.eval r :: .eval l :: .binary i "!=" true :: k) vs m])
    (left : Eval p l m (.ptr ⟨j,0⟩) m) (right : Eval p r m (.ptr .null) m) :
    Eval p (.binary i "!=" l r) m (boolean (j != 0)) m :=
  Eval.pointer_compare plan left right (null_specified _ guarded).1 (null_specified _ guarded).2
    (by rw [ty]; exact (compare_null guarded).2)

theorem choose {i : Info} {yes no : Code} {v : Value} {b : Bool}
    (h : truth v = .ok b) :
    Stable p (.live (.choose i yes no :: k) (v :: vs) m)
      (.live ((if b then yes else no) ++ k) vs m) := by
  refine one ?_ rfl .refl
  change [selectCode i yes no k (v :: vs) m] = _
  simp [selectCode, h]

theorem block {ss : List Stmt} : Stable p (.live (.exec (.block ss) :: k) vs m)
    (.live (ss.map Instr.exec ++ .leave :: k) vs m.enter) := one rfl rfl (.scopes rfl)

theorem seq {ss : List Stmt} : Stable p (.live (.exec (.seq ss) :: k) vs m)
    (.live (ss.map Instr.exec ++ k) vs m) := one rfl rfl .refl

theorem leave {out : Memory} (empty : m.actions = []) (expired : m.leave = out)
    (same : SameInventory m out) :
    Stable p (.live (.leave :: k) vs m) (.live k vs out) := by
  subst out
  refine step (rest := .expire :: k) (ws := vs) ?_ rfl (one rfl rfl same)
  change [State.live (cleanupCode m ++ k) vs m] = _
  simp [cleanupCode, empty]

end Stable
end Theseus.Logic
