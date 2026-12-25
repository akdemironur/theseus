import Theseus.Framework.ProtocolStep

/-! Replay the strengthened invariant in the original indexed scheduler
    judgment. The abstract observation and the race relation are separate
    conclusions. The only induction bound is the index of the logic. -/
noncomputable section
namespace Theseus.Framework.Protocol
open Library.Concurrent Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)
local stepindex Nat

variable {O A X : Type} {p : Program} {c : Library.Concurrent.Source O A} {d : Model O A X}
    {r : Resources X} {rate : O → Nat} {γ : GName} {s : Pool O A} {m : Memory}
    {u : State} {b : Machine O A} {n base : Nat} {Q : Log O A → Int → Prop}

theorem Plan.run (plan : Plan p c d r Q rate) :
    Protected p c d r rate base γ s ⊢ layer p c d Q n (.running s) := by
  induction n generalizing s with
  | zero => rw [layer]; iintro _; ipureintro; trivial
  | succ n ih =>
    have project : Protected p c d r rate base γ s ⊢ Invariant p c d r γ s := erase
    iintro H
    ihave %safe := (project.trans Invariant.progress) $$ H
    ihave %live := (project.trans Invariant.live) $$ H
    iapply layer.next (P:=Protected p c d r rate base γ s) (g:=.running s)
      (p:=p) (c:=c) (d:=d) (Q:=Q) (n:=n) ⟨safe.1,safe.2,live⟩ ?_ $$ H
    intro next run
    cases run with
    | running tick => exact (plan.step tick).trans ((bupd_mono ih).trans layer.update)
    | joined done free cur =>
      obtain ⟨x,tr,joined⟩ := safe.1
      exact project.trans ((Invariant.join plan.verified done free cur).trans
        (layer.finish ⟨s.workers,x,tr,fun t => joined t (by rw [done]; rfl)⟩))

private theorem Plan.setup (plan : Plan p c d r Q rate)
    (path : To p u (.live [] [] m)) (room : d.room (remaining c.workers) m) :
    r.both γ d.start c.workers m ⊢ layer p c d Q n (.setup u) := by
  induction n generalizing u with
  | zero => rw [layer]; iintro _; ipureintro; trivial
  | succ n ih =>
    rcases live_segment path with stop | ⟨i,k,vs,mem,rfl⟩
    · subst u
      refine layer.next ⟨_,.ready⟩ ?_
      intro b step
      cases step with
      | ready => exact (initialPool room).trans plan.run
    · obtain ⟨b,move⟩ := live_progress p (i :: k) vs mem
      refine layer.next ⟨_,.prepare move⟩ ?_
      intro v step
      cases step with
      | prepare next => exact ih (onward path next)

theorem Plan.wp (plan : Plan p c d r Q rate) (γ : GName) :
    initialWorld γ (Theseus.initial p) ⊢ cwp p c d Q (.boot (Theseus.initial p)) := by
  rw [plan.verified.entry]
  change world γ {} ⊢ _
  unfold cwp
  iintro H %n
  cases n with
  | zero => rw [layer]; ipureintro; trivial
  | succ n =>
    iapply layer.next (P:=world γ {}) (g:=.boot c.main)
      (p:=p) (c:=c) (d:=d) (Q:=Q) (n:=n) ⟨_,.boot .block⟩ ?_ $$ H
    intro b run
    cases run with
    | boot =>
      refine BIBase.Entails.trans ?_ layer.update
      iintro W
      imod plan.verified.init γ $$ W with ⟨%m,%built,H⟩
      imodintro
      iapply plan.setup built.1 built.2 $$ H

def IndexedHistory (c : Library.Concurrent.Source O A) (d : Model O A X) :
    Machine O A → Prop
  | .boot _ | .setup _ => Ledger c d c.workers [] d.start
  | .running s => ∃ x, Ledger c d s.workers s.log x ∧ Joined s
  | .finish h _ _ => ∃ ws x, Ledger c d ws h x ∧ ∀ t, (ws t).complete

theorem Plan.all (plan : Plan p c d r Q rate) (path : Path p c (.boot (Theseus.initial p)) b) :
    Safe p c d Q b ∧ ¬Race.DataRace b.events ∧ IndexedHistory c d b := by
  have safe := cwp_sound plan.wp path
  refine ⟨safe,path.raceFree,?_⟩
  cases b with
  | boot | setup => exact issue .empty
  | running s =>
    obtain ⟨x,tr,done⟩ := safe.1
    exact ⟨x,issue tr,done⟩
  | finish h events state =>
    obtain ⟨ws,x,tr,done⟩ := safe.1
    exact ⟨ws,x,issue tr,done⟩

#print axioms Plan.all
end Theseus.Framework.Protocol
