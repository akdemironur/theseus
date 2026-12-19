import Theseus.Logic.Iterator
import Theseus.Logic.GuardLocal
import Theseus.Logic.PointerTest

/-! Scalar array iterator rules. Positions can be copied and compared.
An actual load still requires the exclusive cell permission. -/
noncomputable section
namespace Theseus.Logic.Iter
open Indexed CoreLife Iris Iris.BI
local bi (IProp CppGF)

variable {m : Memory} {o : Owner} {p q : Position} {i j : Nat} {b : Block}
  {prog : Program} {info : Info} {l r e : Expr} {a : Addr} {g : Nat} {γ : GName}
  {x : Value} {xs : List Value}

theorem Live.fixed (h : Live m o) :
    m.unspecifiedEq (o.addr i) (o.addr j) = false := Memory.same_owner_fixed h.extent h.extent

theorem Live.eq (h : Live m o) (hi : i ≤ o.size) (hj : j ≤ o.size)
    (ty : info.ty = .bool)
    (plan : ∀ k vs, outgoing prog (.live (.eval (.binary info "==" l r) :: k) vs m) =
      [.live (.eval l :: .eval r :: .binary info "==" false :: k) vs m,
       .live (.eval r :: .eval l :: .binary info "==" true :: k) vs m])
    (left : Eval prog l m (.ptr (o.addr i)) m) (right : Eval prog r m (.ptr (o.addr j)) m) :
    Eval prog (.binary info "==" l r) m (boolean (i == j)) m := by
  refine Eval.pointer_compare plan left right (h.valid hi).live.fixed (h.valid hj).live.fixed ?_
  rw [ty]
  simp [binaryOp,show isAssign "==" = false by rfl,binaryValue,Memory.relative,
    Owner.addr,comparison,Bind.bind,Except.bind,Pure.pure,Except.pure]
  by_cases eq : i = j
  · simp [eq]
  · have diff : (i : Int) ≠ j := by omega
    simp [beq_eq_false_iff_ne.mpr eq,beq_eq_false_iff_ne.mpr diff]

theorem Live.ne (h : Live m o) (hi : i ≤ o.size) (hj : j ≤ o.size)
    (ty : info.ty = .bool)
    (plan : ∀ k vs, outgoing prog (.live (.eval (.binary info "!=" l r) :: k) vs m) =
      [.live (.eval l :: .eval r :: .binary info "!=" false :: k) vs m,
       .live (.eval r :: .eval l :: .binary info "!=" true :: k) vs m])
    (left : Eval prog l m (.ptr (o.addr i)) m) (right : Eval prog r m (.ptr (o.addr j)) m) :
    Eval prog (.binary info "!=" l r) m (boolean (i != j)) m := by
  refine Eval.pointer_compare plan left right (h.valid hi).live.fixed (h.valid hj).live.fixed ?_
  rw [ty]
  simp [binaryOp,show isAssign "!=" = false by rfl,binaryValue,Memory.relative,
    Owner.addr,comparison,Bind.bind,Except.bind,Pure.pure,Except.pure]
  by_cases eq : i = j
  · simp [eq]
  · have diff : (i : Int) ≠ j := by omega
    simp [bne_iff_ne.mpr eq,bne_iff_ne.mpr diff]

theorem Span.before (span : Span m p q) (more : p.index < q.index) :
    p.index < p.owner.size :=
  span.same.symm ▸ Nat.lt_of_lt_of_le more span.lastValid.bound

theorem Span.dereference (span : Span m p q) (more : p.index < q.index)
    (read : Eval prog e m (.ptr p.addr) m) :
    Eval prog (.unary info "*" false e) m (.loc p.addr) m :=
  Eval.dereference read (span.firstValid.live.designate (span.before more))

theorem Span.increment (span : Span m p q) (more : p.index < q.index)
    (lhs : Eval prog e m (.loc a) m)
    (h : Slot m a b g (.ptr p.owner.ty) .live (.ptr p.addr)) :
    let out := put m a b (.ptr p.next.addr)
    Eval prog (.unary info "++" false e) m (.loc a) out ∧ Span out p.next q := by
  have offset : m.offset (.ptr p.addr) 1 = .ok (.ptr p.next.addr) :=
    span.firstValid.live.offset (j := 1) (span.before more)
  refine ⟨?_,(span.advance more).preserve (Changes.write (W := fun _ => True) h _ trivial)⟩
  intro k vs
  refine To.step (u := .live (.eval e :: .unary info "++" false :: k) vs m) rfl rfl ?_
  refine (lhs _ _).trans (Segment.one ?_ rfl)
  change [applyUnary info "++" false k (.loc a :: vs) m] = _
  have update : unaryOp m info.ty "++" false (.loc a) =
      .ok (put m a b (.ptr p.next.addr),.loc a) := by
    simp [unaryOp,h.modifiable,h.load (by intro eq; cases eq),
      binaryValue,offset,h.write,Bind.bind,Except.bind,Pure.pure,Except.pure]
  simp [applyUnary,pop,checked,update,Bind.bind,Except.bind,Pure.pure,Except.pure]

def borrow (γ : GName) (p : Position) (xs : List Value) :=
  region γ p.addr p.owner.generation p.owner.ty xs

theorem Span.read (span : Span m p q) (length : p.index + (x::xs).length = q.index)
    (ready : x ≠ .uninit) :
    heap γ m ∗ borrow γ p (x::xs) ⊢
      ⌜m.load (.loc p.addr) = .ok x ∧ Span m p.next q⌝ := by
  have more : p.index < q.index := by simp only [List.length_cons] at length; omega
  unfold borrow
  rw [region]
  iintro ⟨W,X,-⟩
  ihave %ok := Indexed.agreement $$ [$W $X]
  ipureintro
  exact ⟨ok.choose_spec.load ready,span.advance more⟩

theorem borrow.lookup (atIndex : xs[i]? = some x) :
    heap γ m ∗ borrow γ p xs ⊢
      ⌜∃ b, Slot m (p.owner.addr (p.index+i)) b p.owner.generation p.owner.ty .live x⌝ := by
  iintro ⟨W,H⟩
  unfold borrow
  ihave ⟨X,-⟩ := region.focus atIndex $$ H
  ihave %slot := Indexed.agreement $$ [$W $X]
  ipureintro
  exact slot

theorem borrow.slots :
    heap γ m ∗ borrow γ p xs ⊢
      ⌜∀ i x, xs[i]? = some x →
        ∃ b, Slot m (p.owner.addr (p.index+i)) b p.owner.generation p.owner.ty .live x⌝ := by
  induction xs generalizing p with
  | nil => iintro _; ipureintro; simp
  | cons y ys ih =>
    unfold borrow at ih ⊢
    rw [region]
    iintro ⟨W,X,H⟩
    ihave %here := Indexed.agreement $$ [$W $X]
    have tail := ih (p := p.next)
    change iprop(heap γ m ∗ region γ (advance p.addr 1) p.owner.generation p.owner.ty ys ⊢ _) at tail
    ihave %later := tail $$ [$W $H]
    ipureintro
    intro j v index
    cases j with
    | zero =>
      cases Option.some.inj index
      exact here
    | succ j =>
      rw [show p.index+(j+1) = p.next.index+j by simp [Position.next]; omega]
      exact later j v index

theorem borrow.split (γ : GName) (p : Position) (xs ys : List Value) :
    borrow γ p (xs ++ ys) ⊢ borrow γ p xs ∗ borrow γ ⟨p.owner,p.index+xs.length⟩ ys :=
  region.split xs ys

theorem borrow.join (γ : GName) (p : Position) (xs ys : List Value) :
    borrow γ p xs ∗ borrow γ ⟨p.owner,p.index+xs.length⟩ ys ⊢ borrow γ p (xs ++ ys) :=
  region.join xs ys

theorem borrow.retired (gone : m.blocks[p.owner.block]? = some none) :
    heap γ m ∗ borrow γ p (x::xs) ⊢ False := by
  unfold borrow
  rw [region]
  iintro ⟨W,X,-⟩
  iapply Indexed.stale gone $$ [$W $X]

theorem borrow.replaced (now : m.blocks[p.owner.block]? = some (some b))
    (changed : b.generation ≠ p.owner.generation) :
    heap γ m ∗ borrow γ p (x::xs) ⊢ False := by
  unfold borrow
  rw [region]
  iintro ⟨W,X,-⟩
  iapply Indexed.wrong_generation now changed $$ [$W $X]

theorem borrow.exclusive {y : Value} {ys : List Value} :
    borrow γ p (x::xs) ∗ borrow γ p (y::ys) ⊢ False := by
  unfold borrow
  rw [region,region]
  iintro ⟨⟨X,-⟩,Y,-⟩
  iapply Indexed.exclusive $$ [$X $Y]

end Theseus.Logic.Iter
