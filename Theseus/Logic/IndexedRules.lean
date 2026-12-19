import Theseus.Logic.IndexedLifetime
import Theseus.Logic.Hoare

/-! Open rules over the same state-indexed WP. Each continuation gets
the indexed heap and an arbitrary caller frame at the resumed store. -/
noncomputable section
namespace Theseus.Logic.Indexed
open Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {m out : Memory} {a : Addr} {b : Block} {t : Ty}
  {i : Info} {g : Nat} {v w : Value} {l r : Expr} {γ : GName}

theorem eval_read (e : Eval p l m (.loc a) m) (h : Slot m a b g t .live w)
    (readable : w ≠ .uninit) : Eval p (.cast i "LValueToRValue" l) m w m :=
  e.cast (by decide) (h.load readable)

theorem eval_assign (hr : Eval p r m v m) (hl : Eval p l m (.loc a) m)
    (h : Slot m a b g t .live w) : Eval p (.binary i "=" l r) m (.loc a) (put m a b v) := by
  intro k vs
  refine To.step (u := .live (.eval r :: .eval l :: .binary i "=" true :: k) vs m) rfl rfl ?_
  refine (hr _ _).trans ((hl _ _).trans (Segment.one ?_ rfl))
  change [applyBinary i "=" true k (.loc a :: v :: vs) m] = _
  have ok : binaryOp m i.ty "=" (.loc a) v = .ok (put m a b v, .loc a) := by
    simp [binaryOp, show isAssign "=" = true by rfl, h.modifiable, h.write,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  simp [applyBinary, operands, ok]

/-- A continuation can depend on the returned exit, memory and added
events. Both it and the caller's frame are quantified before the proof
of the segment, with no restriction on the surrounding code. -/
def Rule (γ : GName) (p : Program) (s : State) (m : Memory)
    (P : Assertion) (k : Code) (vs : Stack) (Q : Ensures) : Prop :=
  ∀ hist post (R : Assertion),
    (∀ e out word, iprop(heap γ out ∗ Q e out word ∗ R ⊢
      wp p (resume k vs e out) (hist ++ word) post)) →
    iprop(heap γ m ∗ P ∗ R ⊢ wp p s hist post)

def Expression (γ : GName) (p : Program) (e : Expr) (m : Memory)
    (P : Assertion) (Q : Ensures) : Prop :=
  ∀ k vs, Rule γ p (.live (.eval e :: k) vs m) m P k vs Q

variable {s : State} {P P' R : Assertion} {Q Q' : Ensures}
  {k : Code} {vs : Stack} {word hist : Word} {post : Post} {exit : Exit}

theorem Rule.use (rule : Rule γ p s m P k vs Q)
    (next : ∀ e out ev, iprop(heap γ out ∗ Q e out ev ⊢
        wp p (resume k vs e out) (hist ++ ev) post)) :
    heap γ m ∗ P ⊢ wp p s hist post := by
  iintro ⟨W,H⟩
  iapply rule hist post iprop(True) (fun e out ev => by
    iintro ⟨W,H,-⟩
    iapply next e out ev $$ [$W $H])
  iframe

theorem Rule.frame (rule : Rule γ p s m P k vs Q) (F : Assertion) :
    Rule γ p s m iprop(P ∗ F) k vs (fun e out ev => iprop(Q e out ev ∗ F)) := by
  intro h Φ R next
  iintro ⟨W,⟨H,F⟩,R⟩
  iapply rule h Φ iprop(F ∗ R) (fun e out ev => by
    iintro ⟨W,H,F,R⟩
    iapply next e out ev
    dsimp only
    iframe)
  iframe

theorem Rule.consequence (rule : Rule γ p s m P k vs Q) (pre : P' ⊢ P)
    (post' : ∀ e out ev, iprop(Q e out ev ⊢ Q' e out ev)) : Rule γ p s m P' k vs Q' := by
  intro h Φ R next
  iintro ⟨W,H,R⟩
  ihave H := pre $$ H
  iapply rule h Φ R (fun e out ev => by
    iintro ⟨W,H,R⟩
    ihave H := post' e out ev $$ H
    iapply next e out ev $$ [$W $H $R])
  iframe

theorem Rule.inspect {φ : Prop} (read : heap γ m ∗ P ⊢ ⌜φ⌝)
    (proof : φ → Rule γ p s m P k vs Q) : Rule γ p s m P k vs Q := by
  intro h Φ R next
  iintro ⟨W,H,F⟩
  ihave %fact := read $$ [$W $H]
  iapply proof fact h Φ R next $$ [$W $H $F]

theorem Rule.lift (path : Segment p s (resume k vs exit out) word)
    (step : heap γ m ∗ P ⊢ |==> (heap γ out ∗ Q exit out word)) :
    Rule γ p s m P k vs Q := by
  intro h Φ R next
  apply path.wp
  refine BIBase.Entails.trans ?_ wp_update
  iintro ⟨W,H,F⟩
  imod step $$ [$W $H] with ⟨W,H⟩
  imodintro
  iapply next exit out word $$ [$W $H $F]

theorem Expression.read (arg : Eval p l m (.loc a) m) (readable : w ≠ .uninit) :
    Expression γ p (.cast i "LValueToRValue" l) m (cell γ a g t .live w)
      (fun e out ev => iprop(⌜e = .value w ∧ out = m ∧ ev = []⌝ ∗ cell γ a g t .live w)) := by
  intro k vs
  apply Rule.inspect agreement
  rintro ⟨b,h⟩
  refine Rule.lift (out := m) (exit := .value w) (eval_read arg h readable k vs) ?_
  iintro ⟨W,X⟩
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,rfl⟩

theorem Expression.assign (rhs : Eval p r m v m) (lhs : Eval p l m (.loc a) m)
    (typed : Shape t v) :
    Expression γ p (.binary i "=" l r) m (cell γ a g t .live w)
      (fun e out ev => iprop(⌜e = .value (.loc a) ∧ m.write (.loc a) v = .ok out ∧ ev = []⌝ ∗
        cell γ a g t .live v)) := by
  intro k vs
  apply Rule.inspect agreement
  rintro ⟨b,h⟩
  refine Rule.lift (out := put m a b v) (exit := .value (.loc a))
    (eval_assign rhs lhs h k vs) ?_
  iintro H
  imod write h typed $$ H with ⟨W,X⟩
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,h.write v,rfl⟩

end Theseus.Logic.Indexed
