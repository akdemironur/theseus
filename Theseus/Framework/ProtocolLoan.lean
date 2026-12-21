import Theseus.Framework.ProtocolCharge

/-! A sealed future contains the private operation's exact target.
    Workers still see the old abstract current at acquisition, and
    the requesting worker is still waiting. Publication is at unlock. -/
noncomputable section
namespace Theseus.Framework.Protocol
open Library.Concurrent Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {O A X : Type} {p : Program} {c : Library.Concurrent.Source O A} {d : Model O A X}
    {r : Resources X} {rate : O → Nat} {γ : GName} {s u : Pool O A} {x : X}
    {t : Bool} {op : O} {a : A} {z : Int} {m : Memory} {base : Nat}
    {Q : Log O A → Int → Prop}

def front (c : Library.Concurrent.Source O A) (d : Model O A X) (rate : O → Nat)
    (base : Nat) (s : Pool O A) := base + bill c d rate s.log

def Available (c : Library.Concurrent.Source O A) (d : Model O A X) (r : Resources X)
    (rate : O → Nat) (base : Nat) (γ : GName) (x : X) (s : Pool O A) :=
  iprop(∃ m, ⌜s.current = .live [] [] m ∧ d.room (remaining s.workers) m ∧
    m.blocks.size = front c d rate base s⌝ ∗ r.both γ x s.workers m)

def Sealed (p : Program) (c : Library.Concurrent.Source O A) (d : Model O A X)
    (r : Resources X) (rate : O → Nat) (base : Nat) (γ : GName) (x : X)
    (s : Pool O A) (t : Bool) :=
  iprop(∃ op v out a z y,
    ⌜Loan p c.toInterface d x s t op v out a z y ∧
      out.blocks.size = front c d rate base s + rate op⌝ ∗
    heap γ out ∗ r.shared γ y out ∗ r.localOwn γ t z ∗
    r.localOwn γ (!t) (s.workers (!t)).last ∗ r.frame γ)

def Guard (p : Program) (c : Library.Concurrent.Source O A) (d : Model O A X)
    (r : Resources X) (rate : O → Nat) (base : Nat) (γ : GName) (x : X)
    (s : Pool O A) :=
  match s.owner with
  | none => Available c d r rate base γ x s
  | some t => Sealed p c d r rate base γ x s t

def Protected (p : Program) (c : Library.Concurrent.Source O A) (d : Model O A X)
    (r : Resources X) (rate : O → Nat) (base : Nat) (γ : GName) (s : Pool O A) :=
  iprop(∃ x, ⌜Ledger c d s.workers s.log x ∧ Joined s⌝ ∗ Guard p c d r rate base γ x s)

theorem erase : Protected p c d r rate base γ s ⊢ Invariant p c d r γ s := by
  unfold Protected Invariant Guard Mutex
  cases s.owner with
  | none =>
    simp only [Available,Free]
    iintro ⟨%x,%fact,%m,%ok,H⟩
    iexists x
    isplitr
    · ipureintro
      exact ⟨fact.1.trace,fact.2⟩
    iexists m
    iframe
    ipureintro
    exact ⟨ok.1,ok.2.1⟩
  | some t =>
    simp only [Sealed,Library.Concurrent.Held]
    iintro ⟨%x,%fact,%op,%v,%out,%a,%z,%y,%ok,H⟩
    iexists x
    isplitr
    · ipureintro
      exact ⟨fact.1.trace,fact.2⟩
    iexists op,v,out,a,z,y
    iframe
    ipureintro
    exact ok.1


theorem lock (exact : Priced p c.toInterface d r rate) (bound : ∀ o, d.eligible o → rate o ≤ d.cost)
    (eligible : d.eligible op) (waiting : (s.workers t).pc = .wait op)
    (cur : s.current = .live [] [] m) :
    Available c d r rate base γ x s ⊢ |==>
      Sealed p c d r rate base γ x (s.acquire t (c.enter t op m)) t := by
  generalize effect : d.apply t op (s.workers t).last x = ans
  obtain ⟨⟨b,z⟩,y⟩ := ans
  unfold Available Sealed
  iintro ⟨%u,%data,H⟩
  have eq : u = m := (State.live.inj (data.1.symm.trans cur)).2.2
  subst u
  have room := data.2.1
  rw [remaining_wait waiting b z] at room
  have openCall := exact γ m x t op (s.workers t).last eligible room.enter
  rw [effect] at openCall
  ihave ⟨W,S,L,U,F⟩ := Resources.split t $$ H
  imod openCall $$ [$W $S $L] with ⟨%v,%out,%facts,W,S,L⟩
  imodintro
  iexists op,v,out,b,z,y
  simp only [Pool.acquire]
  iframe
  ipureintro
  refine ⟨⟨waiting,facts.1,facts.2.1,effect,?_⟩,?_⟩
  · change d.room (remaining s.workers - 1) out
    rw [remaining_wait waiting b z,Nat.add_sub_cancel]
    exact room.charge (by rw [facts.2.2]; exact Nat.add_le_add_left (bound op eligible) _)
  · rw [facts.2.2,data.2.2]
    rfl

theorem instruction {i k vs b} (cur : s.current = .live (i :: k) vs m)
    (step : Step p .all s.current b) :
    Sealed p c d r rate base γ x s t ⊢ Sealed p c d r rate base γ x (s.access t b) t := by
  unfold Sealed
  iintro ⟨%op,%v,%out,%a,%z,%y,%facts,H⟩
  obtain ⟨loan,price⟩ := facts
  iexists op,v,out,a,z,y
  simp only [Pool.access]
  iframe
  ipureintro
  exact ⟨⟨loan.waiting,onward (cur ▸ loan.path) (cur ▸ step),loan.result,loan.effect,loan.budget⟩,
    price⟩

theorem unlock {v : Value} (prior : Ledger c d s.workers s.log x)
    (waiting : (s.workers t).pc = .wait op) (cur : s.current = .live [] [v] m)
    (read : c.observe t op v m = some (a,z)) :
    Sealed p c d r rate base γ x s t ⊢
      ∃ y, ⌜Ledger c d (s.release t m a z).workers (s.release t m a z).log y⌝ ∗
        Available c d r rate base γ y (s.release t m a z) := by
  unfold Sealed Available
  iintro ⟨%o,%w,%out,%b,%j,%y,%facts,W,S,L,U,F⟩
  obtain ⟨loan,price⟩ := facts
  cases PC.wait.inj (waiting.symm.trans loan.waiting)
  have stop := loan.path
  rw [cur] at stop
  obtain ⟨_,same,rfl⟩ := boundary stop
  cases List.cons.inj same |>.1
  cases Option.some.inj (read.symm.trans loan.result)
  iexists y
  isplitr
  · ipureintro
    exact issue (prior.trace.commit waiting loan.effect)
  iexists m
  isplitr
  · ipureintro
    have room := loan.budget
    rw [remaining_wait waiting a z,Nat.add_sub_cancel] at room
    refine ⟨rfl,room,?_⟩
    simp only [front,Pool.release,bill_commit prior.trace waiting,← Nat.add_assoc]
    exact price
  simp only [Pool.release]
  iapply Resources.combine (ws := s.workers) (t := t) (a := a) (z := z) $$ [$W $S $L $U $F]

end Theseus.Framework.Protocol
