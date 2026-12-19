import Theseus.Library.Concurrent.Invariant

/-! A shared invariant cannot be held twice under one heap name.
The argument applies uniformly before, during and after a transfer. -/
noncomputable section
namespace Theseus.Library.Concurrent
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {O A X : Type} {p : Program} {c : Source O A} {d : Model O A X}
  {r : Resources X} {γ : GName} {s u : Pool O A} {ws : Workers O A}
  {x : X} {op : O} {a : A} {z : Int} {t : Bool} {m : Memory}
  {Q : Log O A → Int → Prop}

local stepindex Nat

theorem heap_exclusive {out : Memory} :
    heap γ m ∗ heap γ out ⊢ False := by
  unfold heap inventory
  iintro ⟨⟨%a,-,H⟩,%b,-,G⟩
  ihave %both := ghost_map_auth_valid_2 $$ H G
  exact absurd (DFrac.valid_own_op both.1) (by have : (1 : Qp).val = 1 := rfl; grind)

theorem Mutex.authority {f : Interface O A} :
    Mutex p f d r γ x s ⊢ ∃ m, heap γ m := by
  unfold Mutex
  cases s.owner with
  | none =>
    simp only [Free,Resources.both]
    iintro ⟨%m,-,H,-⟩
    iexists m
    iexact H
  | some =>
    simp only [Held]
    iintro ⟨%op,%v,%m,%a,%z,%y,-,H,-⟩
    iexists m
    iexact H

theorem Mutex.exclusive {f : Interface O A} {y : X} :
    Mutex p f d r γ x s ∗ Mutex p f d r γ y u ⊢ False := by
  iintro ⟨L,R⟩
  ihave ⟨%m,H⟩ := Mutex.authority $$ L
  ihave ⟨%out,G⟩ := Mutex.authority $$ R
  iapply heap_exclusive $$ [$H $G]

theorem Invariant.exclusive :
    Invariant p c d r γ s ∗ Invariant p c d r γ u ⊢ False := by
  unfold Invariant
  iintro ⟨⟨%x,-,L⟩,%y,-,R⟩
  iapply Mutex.exclusive $$ [$L $R]

end Theseus.Library.Concurrent
