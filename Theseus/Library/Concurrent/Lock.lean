import Theseus.Library.Concurrent.Invariant

/-! The only opening of the shared resources is at ownership transfer.
Releasing requires the concrete return value and the matching observed
output. The sealed proof is advanced by each ordinary C++ step. -/
noncomputable section
namespace Theseus.Library.Concurrent
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {O A X : Type} {p : Program} {c : Source O A} {d : Model O A X}
  {r : Resources X} {γ : GName} {s u : Pool O A} {ws : Workers O A}
  {x : X} {op : O} {a : A} {z : Int} {t : Bool} {m : Memory}
  {Q : Log O A → Int → Prop}

theorem acquire (impl : Implements p c.toInterface d r) (eligible : d.eligible op)
    (waiting : (s.workers t).pc = .wait op) (cur : s.current = .live [] [] m) :
    Free d r γ x s ⊢ |==> Held p c.toInterface d r γ x (s.acquire t (c.enter t op m)) t := by
  generalize effect : d.apply t op (s.workers t).last x = ans
  obtain ⟨⟨b,z⟩,y⟩ := ans
  unfold Free Held
  iintro ⟨%u,%data,H⟩
  have eq : u = m := (State.live.inj (data.1.symm.trans cur)).2.2
  subst u
  have room := data.2
  rw [remaining_wait waiting b z] at room
  have openCall := impl γ m x t op (s.workers t).last eligible room.enter
  rw [effect] at openCall
  ihave ⟨W,S,L,U,F⟩ := Resources.split t $$ H
  imod openCall $$ [$W $S $L] with ⟨%v,%out,%facts,W,S,L⟩
  imodintro
  iexists op
  iexists v
  iexists out
  iexists b
  iexists z
  iexists y
  simp only [Pool.acquire]
  iframe
  ipureintro
  refine ⟨waiting,facts.1,facts.2.1,effect,?_⟩
  change d.room (remaining s.workers - 1) out
  rw [remaining_wait waiting b z,Nat.add_sub_cancel]
  exact room.charge facts.2.2

theorem access {f : Interface O A} {i k vs b}
    (cur : s.current = .live (i :: k) vs m) (step : Step p .all s.current b) :
    Held p f d r γ x s t ⊢ Held p f d r γ x (s.access t b) t := by
  unfold Held
  iintro ⟨%op,%v,%out,%a,%z,%y,%h,H⟩
  iexists op
  iexists v
  iexists out
  iexists a
  iexists z
  iexists y
  simp only [Pool.access]
  iframe
  ipureintro
  exact ⟨h.waiting,onward (cur ▸ h.path) (cur ▸ step),h.result,h.effect,h.budget⟩

theorem release {v : Value} (path : Trace c d s.workers s.log x)
    (waiting : (s.workers t).pc = .wait op) (cur : s.current = .live [] [v] m)
    (read : c.observe t op v m = some (a,z)) :
    Held p c.toInterface d r γ x s t ⊢
      ∃ y, ⌜Trace c d (s.release t m a z).workers (s.release t m a z).log y⌝ ∗
        Free d r γ y (s.release t m a z) := by
  unfold Held Free
  iintro ⟨%o,%w,%out,%b,%j,%y,%h,W,S,L,U,F⟩
  cases PC.wait.inj (waiting.symm.trans h.waiting)
  have stop := h.path
  rw [cur] at stop
  obtain ⟨_,same,rfl⟩ := boundary stop
  cases List.cons.inj same |>.1
  cases Option.some.inj (read.symm.trans h.result)
  iexists y
  isplitr
  · ipureintro
    exact path.commit waiting h.effect
  iexists m
  isplitr
  · ipureintro
    have room := h.budget
    rw [remaining_wait waiting a z,Nat.add_sub_cancel] at room
    exact ⟨rfl,room⟩
  simp only [Pool.release]
  iapply Resources.combine (ws := s.workers) (t := t) (a := a) (z := z) $$ [$W $S $L $U $F]

end Theseus.Library.Concurrent
