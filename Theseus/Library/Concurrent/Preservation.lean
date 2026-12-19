import Theseus.Library.Concurrent.Lock

/-! Preservation at every intervention, including interleavings while
a different thread holds the guard. Joining requires a returned worker. -/
noncomputable section
namespace Theseus.Library.Concurrent
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {O A X : Type} {p : Program} {c : Source O A} {d : Model O A X}
  {r : Resources X} {γ : GName} {s u : Pool O A} {ws : Workers O A}
  {x : X} {op : O} {a : A} {z : Int} {t : Bool} {m : Memory}
  {Q : Log O A → Int → Prop}

private theorem Joined.change {v : Worker O A} (ok : Joined s)
    (active : s.round.stage t ≠ .joined) :
    Joined {s with workers := update s.workers t v} := by
  intro u h
  change s.round.stage u = .joined at h
  have ne : u ≠ t := fun eq => active (eq ▸ h)
  simp only [update_other _ _ ne]
  exact ok u h

theorem Tick.joined {f : Interface O A} (tick : Tick p f s u) (ok : Joined s) : Joined u := by
  cases tick with
  | @start t r go =>
    intro i stage
    change r.stage i = .joined at stage
    generalize eq : s.round = old at go
    cases go <;> cases i <;> cases stage
  | @join t r go done _ =>
    intro i stage
    change r.stage i = .joined at stage
    by_cases eq : i = t
    · subst i; exact done
    apply ok
    generalize e : s.round = old at go ⊢
    cases go <;> cases i <;> first | rfl | exact (eq rfl).elim | cases stage
  | @call t op os act _ _ =>
    exact ok.change (t := t) (v := (s.workers t).invoke op) (by rw [act]; decide)
  | @ret t _ act _ =>
    exact ok.change (t := t) (v := (s.workers t).resume) (by rw [act]; decide)
  | @unlock t op v m a z _ waiting _ _ =>
    have ne : s.round.stage t ≠ .joined := by
      intro eq
      have pc := (ok t eq).1
      rw [waiting] at pc; contradiction
    exact ok.change (v := (s.workers t).save a z) ne
  | lock | instruction => exact ok

theorem Mutex.localStep {f : Interface O A} (w : Worker O A) (localStep : u.workers = update s.workers t w)
    (owner : u.owner = s.owner) (cur : u.current = s.current)
    (n : remaining u.workers = remaining s.workers)
    (last : w.last = (s.workers t).last)
    (no : ∀ op, (s.workers t).pc ≠ .wait op) :
    Mutex p f d r γ x s ⊢ Mutex p f d r γ x u := by
  apply Mutex.preserve owner cur n
  · intro i
    rw [localStep]
    by_cases eq : i = t
    · subst i; rw [update_self,last]
    · rw [update_other _ _ eq]
  intro i op waiting
  have ne : i ≠ t := by rintro rfl; exact no op waiting
  rw [localStep,update_other _ _ ne]
  exact waiting

theorem Invariant.step (good : Verified p c d r Q) (tick : Tick p c.toInterface s u) :
    Invariant p c d r γ s ⊢ |==> Invariant p c d r γ u := by
  unfold Invariant
  iintro ⟨%x,%facts,H⟩
  obtain ⟨tr,done⟩ := facts
  have joined := tick.joined done
  cases tick with
  | @start t k go =>
    imodintro
    iexists x
    isplitr
    · ipureintro; exact ⟨tr,joined⟩
    iapply Mutex.preserve (u := s.start t k) (s := s) rfl rfl rfl (fun _ => rfl) (fun _ _ h => h) $$ H
  | @join t k go _ _ =>
    imodintro
    iexists x
    isplitr
    · ipureintro; exact ⟨tr,joined⟩
    iapply Mutex.preserve (u := s.join t k) (s := s) rfl rfl rfl (fun _ => rfl) (fun _ _ h => h) $$ H
  | @call t op os active pc todo =>
    imodintro
    iexists x
    isplitr
    · ipureintro; exact ⟨tr.call pc todo,joined⟩
    iapply Mutex.localStep (s := s) (u := s.call t op) (t := t) ((s.workers t).invoke op)
      rfl rfl rfl (remaining_call pc todo) rfl (fun o => by rw [pc]; intro h; cases h) $$ H
  | @ret t a active pc =>
    imodintro
    iexists x
    isplitr
    · ipureintro; exact ⟨tr.ret pc,joined⟩
    iapply Mutex.localStep (s := s) (u := s.ret t a) (t := t) ((s.workers t).resume)
      rfl rfl rfl (remaining_ret pc) rfl (fun o => by rw [pc]; intro h; cases h) $$ H
  | @lock t op m _ pc free cur =>
    have valid := (tr.legal good.eligible t).2 op pc
    simp only [Mutex,free,show (s.acquire t (c.enter t op m)).owner = some t from rfl]
    imod acquire (x := x) good.method valid pc cur $$ H with H
    imodintro
    iexists x
    isplitr
    · ipureintro; exact ⟨tr,joined⟩
    iexact H
  | @instruction t i k vs m b held cur step =>
    simp only [Mutex,held,show (s.access t b).owner = some t from held]
    imodintro
    iexists x
    isplitr
    · ipureintro; exact ⟨tr,joined⟩
    iapply access (t := t) cur step $$ H
  | @unlock t op v m a z held pc cur read =>
    simp only [Mutex,held,show (s.release t m a z).owner = none from rfl]
    ihave ⟨%y,%tr',H⟩ := release tr pc cur read $$ H
    imodintro
    iexists y
    isplitr
    · ipureintro; exact ⟨tr',joined⟩
    iexact H

end Theseus.Library.Concurrent
