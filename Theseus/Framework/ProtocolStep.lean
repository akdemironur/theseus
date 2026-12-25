import Theseus.Framework.ProtocolLoan

/-! Uniform preservation for every Tick constructor. Local worker
    interventions cannot alter a sealed prediction or spend a credit. -/
noncomputable section
namespace Theseus.Framework.Protocol
open Library.Concurrent Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

structure Plan (p : Program) (c : Library.Concurrent.Source O A) (d : Model O A X)
    (r : Resources X) (Q : Log O A → Int → Prop) (rate : O → Nat) : Prop where
  verified : Verified p c d r Q
  exact : Priced p c.toInterface d r rate
  reserve : ∀ o, d.eligible o → rate o ≤ d.cost

variable {O A X : Type} {p : Program} {c : Library.Concurrent.Source O A} {d : Model O A X}
    {r : Resources X} {rate : O → Nat} {γ : GName} {s u : Pool O A} {x : X}
    {t : Bool} {op : O} {a : A} {z : Int} {m : Memory} {base : Nat}
    {Q : Log O A → Int → Prop}

theorem initialPool (room : d.room (remaining c.workers) m) :
    r.both γ d.start c.workers m ⊢ Protected p c d r rate m.blocks.size γ (.initial c m) := by
  unfold Protected
  iintro H
  iexists d.start
  isplitr
  · ipureintro
    exact ⟨issue .empty,fun t h => by cases t <;> cases h⟩
  simp only [Guard,Pool.initial,Available]
  iexists m
  iframe
  ipureintro
  exact ⟨rfl,room,rfl⟩

private theorem preserve (owner : u.owner = s.owner) (cur : u.current = s.current)
    (charged : bill c d rate u.log = bill c d rate s.log)
    (n : remaining u.workers = remaining s.workers)
    (last : ∀ t, (u.workers t).last = (s.workers t).last)
    (wait : ∀ t op, (s.workers t).pc = .wait op → (u.workers t).pc = .wait op) :
    Guard p c d r rate base γ x s ⊢ Guard p c d r rate base γ x u := by
  unfold Guard
  rw [owner]
  cases s.owner with
  | none =>
    simp only [Available,Resources.both,cur,n,last,front,charged]
    exact .rfl
  | some t =>
    simp only [Sealed,last,front,charged]
    iintro ⟨%op,%v,%out,%a,%z,%y,%facts,H⟩
    obtain ⟨loan,cost⟩ := facts
    iexists op,v,out,a,z,y
    iframe
    ipureintro
    exact ⟨⟨wait t op loan.waiting,cur.symm ▸ loan.path,loan.result,by rw [last]; exact loan.effect,
      by rw [n]; exact loan.budget⟩,cost⟩

theorem localChange (w : Worker O A) (change : u.workers = update s.workers t w)
    (owner : u.owner = s.owner) (cur : u.current = s.current)
    (charged : bill c d rate u.log = bill c d rate s.log)
    (n : remaining u.workers = remaining s.workers)
    (last : w.last = (s.workers t).last)
    (no : ∀ op, (s.workers t).pc ≠ .wait op) :
    Guard p c d r rate base γ x s ⊢ Guard p c d r rate base γ x u := by
  apply preserve owner cur charged n
  · intro i
    rw [change]
    by_cases eq : i = t
    · subst i; rw [update_self,last]
    · rw [update_other _ _ eq]
  intro i op waiting
  have ne : i ≠ t := by rintro rfl; exact no op waiting
  rw [change,update_other _ _ ne]
  exact waiting

-- Repack the certified trace and the join invariant. Only the resources
-- for this particular tick remain to be transferred.
local macro "resume_tick " x:term " with " proof:term ", " done:term : tactic =>
  `(tactic| (imodintro
             iexists $x
             isplitr
             · ipureintro; exact ⟨$proof,$done⟩))

theorem Plan.step (plan : Plan p c d r Q rate) (tick : Tick p c.toInterface s u) :
    Protected p c d r rate base γ s ⊢ |==> Protected p c d r rate base γ u := by
  unfold Protected
  iintro ⟨%x,%facts,H⟩
  obtain ⟨cert,done⟩ := facts
  have tr := cert.trace
  have joined := tick.joined done
  cases tick with
  | @start t k go =>
    resume_tick x with cert, joined
    iapply preserve (u:=s.start t k) (s:=s) rfl rfl rfl rfl (fun _ => rfl) (fun _ _ h => h) $$ H
  | @join t k go _ _ =>
    resume_tick x with cert, joined
    iapply preserve (u:=s.join t k) (s:=s) rfl rfl rfl rfl (fun _ => rfl) (fun _ _ h => h) $$ H
  | @call t op os active pc todo =>
    resume_tick x with issue (tr.call pc todo), joined
    have same : bill c d rate (s.call t op).log = bill c d rate s.log := by
      rw [Pool.call,bill_cons tr]
      rfl
    iapply localChange (s:=s) (u:=s.call t op) (t:=t) ((s.workers t).invoke op)
      rfl rfl rfl same (remaining_call pc todo) rfl (fun o => by rw [pc]; intro h; cases h) $$ H
  | @ret t a active pc =>
    resume_tick x with issue (tr.ret pc), joined
    have same : bill c d rate (s.ret t a).log = bill c d rate s.log := by
      rw [Pool.ret,bill_cons tr]
      rfl
    iapply localChange (s:=s) (u:=s.ret t a) (t:=t) ((s.workers t).resume)
      rfl rfl rfl same (remaining_ret pc) rfl (fun o => by rw [pc];intro h;cases h) $$ H
  | @lock t op m _ pc free cur =>
    have valid := (tr.legal plan.verified.eligible t).2 op pc
    simp only [Guard,free,show (s.acquire t (c.enter t op m)).owner = some t from rfl]
    imod lock (x:=x) plan.exact plan.reserve valid pc cur $$ H with H
    resume_tick x with cert, joined
    iexact H
  | @instruction t i k vs m b held cur step =>
    simp only [Guard,held,show (s.access t b).owner = some t from held]
    resume_tick x with cert, joined
    iapply instruction (t:=t) cur step $$ H
  | @unlock t op v m a z held pc cur read =>
    simp only [Guard,held,show (s.release t m a z).owner = none from rfl]
    ihave ⟨%y,%after,H⟩ := unlock cert pc cur read $$ H
    resume_tick y with after, joined
    iexact H

end Theseus.Framework.Protocol
