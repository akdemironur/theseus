import Theseus.Logic.WP
import Theseus.Logic.Rules

/-! A continuation receives the actual state of the live caller. The
history parameter of a postcondition is the word *added* by the callee.
The frame is transferred even if the stack is about to be unwound. -/
noncomputable section
namespace Theseus.Logic
open Iris Iris.BI RollbackTrace
local bi (IProp CppGF)

inductive Exit where
  | fall
  | value (v : Value)
  | ret (v : Value)
  | raised (ex : ExceptionObject)

def resume (k : Code) (vs : Stack) (e : Exit) (m : Memory) : State :=
  match e with
  | .fall => .live k vs m
  | .value v => .live k (v :: vs) m
  | .ret v => .live (.jump .ret :: k) (v :: vs) m
  | .raised ex => .live (.propagate ex :: k) vs m

abbrev Ensures := Exit → Memory → Word → Assertion

def cont (γ : GName) (p : Program) (k : Code) (vs : Stack) (Q : Ensures)
    (w : Word) (Φ : Post) : Assertion := iprop(
  ∀ e m v, world γ m -∗ Q e m v -∗ wp p (resume k vs e m) (w ++ v) Φ)

/-- The continuation is a linear resource. Its client may retain a
disjoint frame. Universal quantification over Φ prevents any assumption
about what the rest of the program does. -/
def Triple (γ : GName) (p : Program) (s : State) (m : Memory)
    (P : Assertion) (k : Code) (vs : Stack) (Q : Ensures) : Prop :=
  ∀ w Φ, iprop(world γ m ∗ P ∗ cont γ p k vs Q w Φ ⊢ wp p s w Φ)

def ExprWP (γ : GName) (p : Program) (e : Expr) (m : Memory)
    (P : Assertion) (Q : Ensures) : Prop :=
  ∀ k vs, Triple γ p (.live (.eval e :: k) vs m) m P k vs Q

def StmtWP (γ : GName) (p : Program) (s : Stmt) (m : Memory)
    (P : Assertion) (Q : Ensures) : Prop :=
  ∀ k vs, Triple γ p (.live (.exec s :: k) vs m) m P k vs Q

def Call (γ : GName) (p : Program) (i : Info) (name : String) (order : List Nat)
    (args : Stack) (m : Memory) (P : Assertion) (k : Code) (vs : Stack) (Q : Ensures) : Prop :=
  Triple γ p (.live (.invoke i name order :: k) args m) m P k vs Q

variable {p : Program} {γ : GName} {m m' : Memory} {k : Code} {vs : Stack} {s : State}
  {P P' R : Assertion} {Q Q' : Ensures} {w v : Word} {Φ : Post} {e : Exit}

theorem Triple.use (proof : Triple γ p s m P k vs Q)
    (next : ∀ e m' v, iprop(world γ m' ∗ Q e m' v ⊢ wp p (resume k vs e m') (w ++ v) Φ)) :
    world γ m ∗ P ⊢ wp p s w Φ := by
  iintro ⟨W,H⟩
  iapply proof w Φ
  iframe
  unfold cont
  iintro %x %out %ev W H
  iapply next x out ev $$ [$W $H]

theorem Triple.consequence (proof : Triple γ p s m P k vs Q)
    (pre' : P' ⊢ P) (post' : ∀ e out v, iprop(Q e out v ⊢ Q' e out v)) :
    Triple γ p s m P' k vs Q' := by
  intro hist post
  iintro ⟨W,H,K⟩
  iapply proof hist post
  ihave H := pre' $$ H
  iframe W H
  unfold cont
  iintro %x %out %ev W H
  iapply K $$ %x %out %ev W
  iapply post' x out ev $$ H

theorem Triple.frame (proof : Triple γ p s m P k vs Q) (R : Assertion) :
    Triple γ p s m iprop(P ∗ R) k vs (fun e out v => iprop(Q e out v ∗ R)) := by
  intro hist post
  iintro ⟨W,⟨H,F⟩,K⟩
  iapply proof hist post
  iframe W H
  unfold cont
  iintro %x %out %ev W H
  iapply K $$ %x %out %ev W
  dsimp only
  iframe

/-- Read pure facts from the current physical interpretation and
keep the original resources for a state-changing rule. -/
theorem Triple.inspect {φ : Prop} (read : world γ m ∗ P ⊢ ⌜φ⌝)
    (proof : φ → Triple γ p s m P k vs Q) : Triple γ p s m P k vs Q := by
  intro hist post
  iintro ⟨W,H,K⟩
  ihave %fact := read $$ [$W $H]
  iapply proof fact hist post
  iframe

theorem Triple.lift (path : Segment p s (resume k vs e m') v)
    (resources : world γ m ∗ P ⊢ |==> (world γ m' ∗ Q e m' v)) :
    Triple γ p s m P k vs Q := by
  intro hist post
  apply Segment.wp path
  refine BIBase.Entails.trans ?_ wp_update
  unfold cont
  iintro ⟨W,H,K⟩
  imod resources $$ [$W $H] with ⟨W,H⟩
  imodintro
  iapply K $$ %e %m' %v W H

theorem Eval.triple {expr : Expr} {value : Value}
    (proof : Eval p expr m value m')
    (resources : world γ m ∗ P ⊢ |==> (world γ m' ∗ Q (.value value) m' [])) :
    ExprWP γ p expr m P Q :=
  fun k vs => Triple.lift (e := .value value) (m' := m') (proof k vs) resources

theorem Exec.triple {stmt : Stmt} (proof : Exec p stmt m m')
    (resources : world γ m ∗ P ⊢ |==> (world γ m' ∗ Q .fall m' [])) :
    StmtWP γ p stmt m P Q :=
  fun k vs => Triple.lift (e := .fall) (m' := m') (proof k vs) resources

theorem wp_call_orders {i : Info} {f : String} {args : List Expr}
    (h : ∀ u, Step p .all (.live (.eval (.call i f args) :: k) vs m) u → P ⊢ wp p u w Φ) :
    P ⊢ wp p (.live (.eval (.call i f args) :: k) vs m) w Φ := by
  apply wp_next
  intro t ht
  simpa only [observe, List.append_nil] using h t ht

end Theseus.Logic
