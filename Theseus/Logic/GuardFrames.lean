import Theseus.Logic.Guard
import Theseus.Logic.Heap

/-! Resource accounting for the finite lexical footprint of attempt.
The two parameters and the saved member become logical resources.
The caller's old slots remain arbitrary throughout. -/
namespace Theseus.Logic.Guard

def firstParam (c : Caller) (n a : Int) : Memory :=
  ⟨#[none,some (c.cell n),c.left,c.right,some (integer a)],
    {names := [("d5",addr 4),("d4",x)],owned := [4]} :: c.scopes⟩

def releaseB (c : Caller) (n a b : Int) (u : Bool) : Memory :=
  let m := destroyed c n a b (n+1) u
  {m with blocks := m.blocks.setIfInBounds 5 none}

def callerOut (c : Caller) (n : Int) (u : Bool) : Memory :=
  if u then thrown c n else normal c n

private theorem atSlot {j : Nat} (h : j < 12) :
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
    j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by omega

/- The bound is on the number of blocks at a cut, never on transitions. -/
local macro "old_slots " n:num : tactic =>
  `(tactic| (
    intro j block z ne ok
    have bound : j < $n := ok.bound
    rcases atSlot (Nat.lt_of_lt_of_le bound (by decide)) with
      s | s | s | s | s | s | s | s | s | s | s | s <;> subst j <;>
      try first | exact ok.transport rfl rfl
                | exact False.elim (ne rfl)
                | exact False.elim ((by decide : ¬ _ < $n) bound)))

theorem frame_a (c : Caller) (n a : Int) :
    Preserves (c.mem n) (firstParam c n a) (addr 4) := by
  old_slots 4

theorem frame_b (c : Caller) (n a b : Int) :
    Preserves (firstParam c n a) (entering c n a b).enter (addr 5) := by
  old_slots 5

theorem frame_constructor (c : Caller) (n a b : Int) :
    Preserves (entering c n a b).enter (constructed c n a b) saved := by
  old_slots 6

theorem frame_reserve (c : Caller) (n a b : Int) :
    Preserves (constructed c n a b) (localMem c n a b n reserved) Addr.null := by
  old_slots 9

/-- The intervening scalar is reserved at this first cut and expired
at the next. No point can have been issued for it at the first cut. -/
theorem frame_release (c : Caller) (n a b : Int) (u : Bool) :
    Preserves (localMem c n a b (n+1) reserved) (owed c n a b (n+1) u) Addr.null := by
  cases u <;> old_slots 10
  all_goals
    rename_i block z ne ok bound
    have eq : some (some reserved) = some (some block) := ok.present
    cases eq
    exact False.elim (by cases (show Phase.reserved = .live from ok.live))

theorem frame_destructor (c : Caller) (n a b v : Int) (u : Bool) :
    Preserves (putInt (owed c n a b v u) x (c.cell v) n) (destroyed c n a b v u) saved := by
  cases u
  · old_slots 10
    rename_i block z ne ok bound
    have eq : some (some guardBlock) = some (some block) := ok.present
    cases eq
    exact False.elim (by cases (show some objTy = some Ty.int from ok.ty))
  · old_slots 11
    rename_i block z ne ok bound
    have eq : some (some guardBlock) = some (some block) := ok.present
    cases eq
    exact False.elim (by cases (show some objTy = some Ty.int from ok.ty))

theorem frame_drop_b (c : Caller) (n a b : Int) (u : Bool) :
    Preserves (destroyed c n a b (n+1) u) (releaseB c n a b u) (addr 5) := by
  cases u
  · old_slots 11
  · old_slots 12

theorem frame_drop_a (c : Caller) (n a b : Int) (u : Bool) :
    Preserves (releaseB c n a b u) (callerOut c n u) (addr 4) := by
  cases u
  · old_slots 11
  · old_slots 12

end Theseus.Logic.Guard
