import Theseus.Library.Concurrent.Progress
import Theseus.Library.Concurrent.MachineRace

/-! Concurrent weakest precondition. One guarded obligation per actual
transition. Universal quantification over indices checks every finite
prefix. No bound on paths or instruction count is a client premise. -/
noncomputable section
namespace Theseus.Library.Concurrent
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {O A X : Type} {p : Program} {c : Source O A} {d : Model O A X}
  {r : Resources X} {γ : GName} {s u : Pool O A} {ws : Workers O A}
  {x : X} {op : O} {a : A} {z : Int} {t : Bool} {m : Memory}
  {Q : Log O A → Int → Prop}

def Complete (c : Source O A) (d : Model O A X) (h : Log O A) :=
  ∃ ws x, Trace c d ws h x ∧ ∀ t, (ws t).complete

def Safe (p : Program) (c : Source O A) (d : Model O A X)
    (Q : Log O A → Int → Prop) : Machine O A → Prop
  | .boot b => ∃ v, Advance p c (.boot b) v
  | .setup b => ∃ v, Advance p c (.setup b) v
  | .running s =>
    (∃ x, Trace c d s.workers s.log x ∧ Joined s) ∧ Enabled p c s ∧
      (∃ k vs m, s.current = .live k vs m)
  | .finish h es b => Complete c d h ∧
    match b with
    | .live .. => ∃ v, Advance p c (.finish h es b) v
    | .final o => allowed (Q h) (fun _ => False) o

def layer (p : Program) (c : Source O A) (d : Model O A X) (Q : Log O A → Int → Prop) :
    Nat → Machine O A → Assertion
  | 0, _ => iprop(True)
  | n+1, s => iprop(|==> (⌜Safe p c d Q s⌝ ∗
      ∀ b, ⌜Advance p c s b⌝ -∗ ▷ layer p c d Q n b))

def cwp (p : Program) (c : Source O A) (d : Model O A X)
    (Q : Log O A → Int → Prop) (g : Machine O A) :=
  iprop(∀ n : Nat, layer p c d Q n g)

variable {g b : Machine O A} {n : Nat} {P : Assertion}
  {h : Log O A} {es : List Race.Event} {v : State}

theorem layer.update : (|==> layer p c d Q n g) ⊢ layer p c d Q n g := by
  cases n with
  | zero => simp only [layer]; iintro _; ipureintro; trivial
  | succ => rw [layer]; exact bupd_trans

theorem layer.next (safe : Safe p c d Q g)
    (continueAt : ∀ b, Advance p c g b → P ⊢ layer p c d Q n b) :
    P ⊢ layer p c d Q (n+1) g := by
  rw [layer]
  iintro H
  imodintro
  isplitr
  · ipureintro; exact safe
  iintro %b %step
  inext
  iapply continueAt b step $$ H

theorem layer.finish (allDone : Complete c d h) {w : Word} :
    wp p v w (results (Q h) (fun _ => False)) ⊢ layer p c d Q n (.finish h es v) := by
  induction n generalizing v w with
  | zero => rw [layer]; iintro _; ipureintro; trivial
  | succ n ih =>
    rw [layer,wp_unfold]
    cases v with
    | final o =>
      simp only [pre,results]
      iintro H
      imod H with %ok
      imodintro
      isplitr
      · ipureintro; exact ⟨allDone,ok⟩
      iintro %b %step
      cases step with | finish bad => cases bad
    | live k vs m =>
      simp only [pre]
      iintro H
      imod H with ⟨%progress,H⟩
      imodintro
      isplitr
      · ipureintro
        obtain ⟨u,run⟩ := progress
        exact ⟨allDone,u |> Machine.finish h es,Advance.finish run⟩
      iintro %b %step
      cases step with
      | @finish _ _ _ u move =>
        ispecialize H $$ %u %move
        inext
        iapply ih $$ H

theorem Invariant.live :
    Invariant p c d r γ s ⊢ ⌜∃ k vs m, s.current = .live k vs m⌝ := by
  unfold Invariant Mutex
  cases s.owner with
  | none =>
    simp only [Free]
    iintro ⟨%x,-,%m,%current,-⟩
    ipureintro
    exact ⟨_,_,_,current.1⟩
  | some t =>
    simp only [Held]
    iintro ⟨%x,-,%op,%v,%out,%a,%z,%y,%loan,-⟩
    ipureintro
    rcases live_segment loan.path with stop | ⟨i,k,vs,m,cur⟩
    · exact ⟨_,_,_,stop⟩
    · exact ⟨_,_,_,cur⟩

theorem Invariant.run (good : Verified p c d r Q) :
    Invariant p c d r γ s ⊢ layer p c d Q n (.running s) := by
  induction n generalizing s with
  | zero => rw [layer]; iintro _; ipureintro; trivial
  | succ n ih =>
    iintro H
    ihave %safe := Invariant.progress $$ H
    ihave %live := Invariant.live $$ H
    iapply layer.next (P := Invariant p c d r γ s) (g := .running s)
      (p := p) (c := c) (d := d) (Q := Q) (n := n) ⟨safe.1,safe.2,live⟩ ?_ $$ H
    intro next run
    cases run with
    | running tick =>
      refine (Invariant.step good tick).trans ((bupd_mono ih).trans layer.update)
    | joined done free cur =>
      obtain ⟨x,tr,joined⟩ := safe.1
      exact (Invariant.join good done free cur).trans
        (layer.finish ⟨s.workers,x,tr,fun t => joined t (by rw [done]; rfl)⟩)

end Theseus.Library.Concurrent
