import Theseus.Library.Concurrent.Adequacy
import Theseus.SemanticLaws

/-! Recover the actual resources at the last join. After that transition
the assertion describes the suspended *start* of the sequential suffix,
with a reachability proof to the current state. This permits proving
live-store facts even when the observed machine has erased its memory. -/
noncomputable section
namespace Theseus.Library.Concurrent
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {O A X : Type} {p : Program} {c : Source O A} {d : Model O A X}
    {r : Resources X} {γ : GName} {a b : Machine O A}
    {Q : Log O A → Int → Prop} {h : Log O A} {es : List Race.Event} {u : State}

def Returned (p : Program) (c : Source O A) (d : Model O A X) (r : Resources X)
    (γ : GName) (h : Log O A) (es : List Race.Event) (u : State) :=
  iprop(∃ m ws x,
    ⌜Path p c (.boot (initial p)) (.finish h es (c.finish m)) ∧
      Reaches p .all (c.finish m) u ∧ Trace c d ws h x ∧
      (∀ t, (ws t).complete) ∧ m.blocks.size + d.finalCost ≤ 2^31⌝ ∗ r.both γ x ws m)

def Snapshot (p : Program) (c : Source O A) (d : Model O A X) (r : Resources X) (γ : GName) :
    Machine O A → Assertion
  | .boot _ => world γ {}
  | .setup v => iprop(∃ m, ⌜To p v (.live [] [] m) ∧ d.room (remaining c.workers) m⌝ ∗
      r.both γ d.start c.workers m)
  | .running s => Invariant p c d r γ s
  | .finish log events v => Returned p c d r γ log events v

theorem Returned.onward {v : State} (step : Step p .all u v) :
    Returned p c d r γ h es u ⊢ Returned p c d r γ h es v := by
  unfold Returned
  iintro ⟨%m,%ws,%x,%facts,H⟩
  obtain ⟨path,run,ok⟩ := facts
  iexists m,ws,x
  iframe
  ipureintro
  obtain ⟨_,walk⟩ := Logic.observed run
  exact ⟨path,(walk.trans (.single step)).reaches,ok⟩

theorem Snapshot.step (proof : Verified p c d r Q)
    (path : Path p c (.boot (initial p)) a) (step : Advance p c a b) :
    Snapshot p c d r γ a ⊢ |==> Snapshot p c d r γ b := by
  cases step with
  | boot => exact proof.init γ
  | prepare move =>
    simp only [Snapshot]
    iintro ⟨%m,%facts,H⟩
    imodintro
    iexists m
    iframe
    ipureintro
    exact ⟨onward facts.1 move,facts.2⟩
  | ready =>
    simp only [Snapshot]
    iintro ⟨%u,%facts,H⟩
    obtain ⟨_,_,rfl⟩ := boundary facts.1
    imodintro
    iapply Invariant.allocate facts.2 $$ H
  | running tick => exact Invariant.step proof tick
  | @joined s m done free cur =>
    simp only [Snapshot,Invariant,Mutex,free,Free,Returned]
    iintro ⟨%x,%facts,%v,%data,H⟩
    have eq : v = m := (State.live.inj (data.1.symm.trans cur)).2.2
    subst v
    have room := data.2
    unfold Model.room at room
    imodintro
    iexists m,s.workers,x
    iframe
    ipureintro
    exact ⟨path.snoc (.joined done free cur),.refl,facts.1,
      fun t => facts.2 t (by rw [done]; rfl),by omega⟩
  | finish move =>
    simp only [Snapshot]
    iintro H
    imodintro
    iapply Returned.onward move $$ H

theorem Verified.snapshot (proof : Verified p c d r Q)
    (path : Path p c (.boot (initial p)) b) :
    world γ {} ⊢ |==> Snapshot p c d r γ b := by
  induction path with
  | refl => simp only [Snapshot]; iintro H; imodintro; iexact H
  | snoc path step ih =>
    iintro H
    imod ih $$ H with H
    iapply Snapshot.step proof path step $$ H

theorem Verified.recover (proof : Verified p c d r Q)
    (path : Path p c (.boot (initial p)) (.finish h es u)) :
    ⊢ |==> ∃ γ, Returned p c d r γ h es u := by
  imod Logic.allocate {} with ⟨%γ,H⟩
  have resume := proof.snapshot (γ := γ) path
  simp only [Snapshot] at resume
  imod resume $$ H with R
  imodintro
  iexists γ
  iexact R

end Theseus.Library.Concurrent
