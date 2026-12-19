import Theseus.Logic.Certified
import Theseus.Logic.Changes
import Theseus.Logic.IndexedLoop

/-! Abstract methods over an arbitrary logical state. The receiver has a
stable address, a structural condition, and a spatial representation.
Additional resources model reference arguments and independent borrows. -/
noncomputable section
namespace Theseus.Logic.Indexed
open Iris Iris.BI
local bi (IProp CppGF)

structure View (σ : Type) where
  loc : Addr
  live : Memory → Prop
  own : GName → σ → Assertion
  address : ∀ {m}, live m → m.address (.loc loc) = .ok (.ptr loc)

variable {σ : Type} {c : View σ} {p : Program} {name : String} {args : Stack}
  {before after : σ} {value : Value} {cost : Nat} {writes : Nat → Prop}
  {P Q : GName → Assertion} {m : Memory} {i : Info} {k : Code} {vs : Stack}
  {γ : GName} {self arg : Expr} {v : Value} {R : Assertion} {w : Word} {Φ : Post}

def View.result (c : View σ) (γ : GName) (m : Memory) (after : σ) (value : Value)
    (cost : Nat) (writes : Nat → Prop) (Q : GName → Assertion) : Ensures :=
  fun e out ev => iprop(⌜e = .value value ∧ ev = [] ∧ c.live out ∧ Changes m out cost writes⌝ ∗
    c.own γ after ∗ Q γ)

/-- Method entry after argument gathering. A constant observer can use
the same state on both sides and an empty write set. -/
def Method (p : Program) (name : String) (c : View σ) (args : Stack)
    (before after : σ) (value : Value) (cost : Nat) (writes : Nat → Prop)
    (P Q : GName → Assertion) (J : Judgment := Rule) : Prop :=
  ∀ γ i k vs m order stack, gather order stack = (.ptr c.loc :: args,vs) →
    Object.Ordinary k → c.live m → m.blocks.size + cost ≤ 2^31 →
    J γ p (.live (.invoke i name order :: k) stack m) m (iprop(c.own γ before ∗ P γ))
      k vs (c.result γ m after value cost writes Q)

theorem Method.rule
    (h : Method p name c args before after value cost writes P Q Certified) :
    Method p name c args before after value cost writes P Q :=
  fun γ i k vs m order stack hd phase live room =>
    (h γ i k vs m order stack hd phase live room).rule

/-- The client gets the post-state and an independent frame in the
resumed store. Neither its block array nor its prefix is fixed here. -/
def Apply (γ : GName) (p : Program) (call : Expr) (m : Memory) (k : Code) (vs : Stack)
    (c : View σ) (before after : σ) (value : Value) (cost : Nat) (writes : Nat → Prop)
    (P Q : GName → Assertion) : Prop :=
  Rule γ p (.live (.eval call :: k) vs m) m (iprop(c.own γ before ∗ P γ))
    k vs (c.result γ m after value cost writes Q)

theorem Method.nullary (spec : Method p name c [] before after value cost writes P Q)
    (receiver : Eval p self m (.ptr c.loc) m)
    (ok : Object.Ordinary k) (live : c.live m) (room : m.blocks.size + cost ≤ 2^31) :
    Apply γ p (.call i name [self]) m k vs c before after value cost writes P Q := by
  intro hist post frame next
  apply To.wp Arguments.call1
  apply To.wp (receiver _ _)
  exact spec γ i k vs m [0] (.ptr c.loc :: vs) rfl ok live room hist post frame next

theorem Method.unary (spec : Method p name c [v] before after value cost writes P Q)
    (receiver : Eval p self m (.ptr c.loc) m) (argument : Eval p arg m v m)
    (ok : Object.Ordinary k) (live : c.live m) (room : m.blocks.size + cost ≤ 2^31) :
    Apply γ p (.call i name [self,arg]) m k vs c before after value cost writes P Q := by
  intro hist post frame next
  apply wp_call2 receiver argument
  intro order stack hd
  exact spec γ i k vs m order stack hd ok live room hist post frame next

theorem Apply.use {call : Expr}
    (rule : Apply γ p call m k vs c before after value cost writes P Q)
    (next : ∀ out, c.live out → Changes m out cost writes →
      heap γ out ∗ c.own γ after ∗ Q γ ∗ R ⊢ wp p (.live k (value :: vs) out) w Φ) :
    heap γ m ∗ c.own γ before ∗ P γ ∗ R ⊢ wp p (.live (.eval call :: k) vs m) w Φ := by
  iintro ⟨W,H,A,F⟩
  iapply rule w Φ R (fun e out ev => by
    unfold View.result
    iintro ⟨W,⟨%facts,H,A⟩,F⟩
    obtain ⟨rfl,rfl,live,change⟩ := facts
    simp only [resume,List.append_nil]
    iapply next out live change $$ [$W $H $A $F])
  iframe

/-- A read-only pointer to the receiver from its source glvalue. -/
theorem View.receiver {cls : String} {cat : Cat} {site : String}
    (live : c.live m) (obj : Eval p self m (.loc c.loc) m) :
    Eval p (.unary ⟨.ptr (.record cls),cat,site⟩ "&" false self) m (.ptr c.loc) m :=
  Object.addressOf obj (c.address live)

end Theseus.Logic.Indexed
