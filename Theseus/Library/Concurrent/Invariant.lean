import Theseus.Library.Concurrent.Protocol
import Theseus.Library.Concurrent.Boundary

/-! With a free mutex the authoritative heap agrees with the current
store. During a critical section the owner holds the unique protected
resources for a common target, together with a proof that every ordinary
continuation reaches that very target. Only release can publish them.
Main's frame and the other worker's output remain separate. -/
noncomputable section
namespace Theseus.Library.Concurrent
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {O A X : Type} {p : Program} {c : Source O A} {d : Model O A X}
  {r : Resources X} {γ : GName} {s u : Pool O A} {ws : Workers O A}
  {x : X} {op : O} {a : A} {z : Int} {t : Bool} {m : Memory}
  {Q : Log O A → Int → Prop}

def Joined (s : Pool O A) :=
  ∀ t, s.round.stage t = .joined → (s.workers t).complete

def Free (d : Model O A X) (r : Resources X) (γ : GName) (x : X) (s : Pool O A) :=
  iprop(∃ m, ⌜s.current = .live [] [] m ∧ d.room (remaining s.workers) m⌝ ∗
    r.both γ x s.workers m)

structure Loan (p : Program) (c : Interface O A) (d : Model O A X) (x : X)
    (s : Pool O A) (t : Bool) (op : O) (v : Value) (out : Memory) (a : A) (z : Int) (y : X) : Prop where
  waiting : (s.workers t).pc = .wait op
  path : To p s.current (.live [] [v] out)
  result : c.observe t op v out = some (a,z)
  effect : d.apply t op (s.workers t).last x = ((a,z),y)
  budget : d.room (remaining s.workers - 1) out

def Held (p : Program) (c : Interface O A) (d : Model O A X) (r : Resources X)
    (γ : GName) (x : X) (s : Pool O A) (t : Bool) :=
  iprop(∃ op v out a z y, ⌜Loan p c d x s t op v out a z y⌝ ∗
    heap γ out ∗ r.shared γ y out ∗ r.localOwn γ t z ∗
    r.localOwn γ (!t) (s.workers (!t)).last ∗ r.frame γ)

def Mutex (p : Program) (c : Interface O A) (d : Model O A X) (r : Resources X)
    (γ : GName) (x : X) (s : Pool O A) :=
  match s.owner with
  | none => Free d r γ x s
  | some t => Held p c d r γ x s t

def Invariant (p : Program) (c : Source O A) (d : Model O A X) (r : Resources X)
    (γ : GName) (s : Pool O A) :=
  iprop(∃ x, ⌜Trace c d s.workers s.log x ∧ Joined s⌝ ∗ Mutex p c.toInterface d r γ x s)

theorem Resources.split (t : Bool) :
    r.both γ x ws m ⊢ heap γ m ∗ r.shared γ x m ∗ r.localOwn γ t (ws t).last ∗
      r.localOwn γ (!t) (ws (!t)).last ∗ r.frame γ := by
  unfold both
  cases t <;> simp only [Bool.not_true,Bool.not_false] <;> iintro ⟨W,S,L,R,F⟩ <;> iframe

theorem Resources.combine :
    heap γ m ∗ r.shared γ x m ∗ r.localOwn γ t z ∗ r.localOwn γ (!t) (ws (!t)).last ∗ r.frame γ ⊢
      r.both γ x (update ws t ((ws t).save a z)) m := by
  unfold both
  cases t <;> simp [update,Worker.save]
  iintro ⟨W,S,L,R,F⟩
  iframe

theorem Invariant.allocate (room : d.room (remaining c.workers) m) :
    r.both γ d.start c.workers m ⊢ Invariant p c d r γ (.initial c m) := by
  unfold Invariant
  iintro H
  iexists d.start
  isplitr
  · ipureintro
    exact ⟨.empty,fun t h => by cases t <;> cases h⟩
  simp only [Mutex,Pool.initial,Free]
  iexists m
  iframe
  ipureintro
  exact ⟨rfl,room⟩

theorem Mutex.preserve {f : Interface O A}
    (owner : u.owner = s.owner) (cur : u.current = s.current)
    (n : remaining u.workers = remaining s.workers)
    (last : ∀ t, (u.workers t).last = (s.workers t).last)
    (wait : ∀ t op, (s.workers t).pc = .wait op → (u.workers t).pc = .wait op) :
    Mutex p f d r γ x s ⊢ Mutex p f d r γ x u := by
  unfold Mutex
  rw [owner]
  cases s.owner with
  | none =>
    simp only [Free,Resources.both,cur,n,last]
    exact .rfl
  | some t =>
    simp only [Held,last]
    iintro ⟨%op,%v,%out,%a,%z,%y,%loan,H⟩
    iexists op
    iexists v
    iexists out
    iexists a
    iexists z
    iexists y
    iframe
    ipureintro
    exact ⟨wait t op loan.waiting,cur.symm ▸ loan.path,loan.result,by rw [last]; exact loan.effect,
      by rw [n]; exact loan.budget⟩

end Theseus.Library.Concurrent
