import Theseus.Framework.MethodBlock
import Theseus.Library.Padding

/-! A pointer declared in a surrounding scope survives an arbitrary number
    of inner scopes. Track the exact previous slot and expired suffix. -/
namespace Theseus.Framework
open Logic Logic.Indexed Library
variable {m : Memory} {a b : Addr} {id : String} {t : Ty} {n : Nat}
  {p : Program} {k : Code} {vs : Stack}

abbrev parked (m : Memory) (id : String) (t : Ty) (a : Addr) (n : Nat) :=
  Method.padded (savedPtr m id t a) n

theorem parked.lookup :
    (parked m id t a n).lookup id = .ok (.loc (PointerLocal.addr m)) := by
  simp [parked,Method.padded,savedPtr,PointerLocal.place,Memory.lookup,List.lookup]
  rfl

theorem parked.slot (nz : m.blocks.size ≠ 0) (runtime : m.constantFloor = none) :
    Slot (parked m id t a n) (PointerLocal.addr m) (PointerLocal.filled id t a)
      0 (.ptr t) .live (.ptr a) := by
  refine ⟨nz,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,PointerLocal.runtime id (PointerLocal.filled id t a) runtime⟩
  have lt : m.blocks.size < (savedPtr m id t a).blocks.size := by
    simp [savedPtr,PointerLocal.place]
  exact (Object.holes_at lt n).trans (by simp [savedPtr,PointerLocal.place])

theorem parked.updated (nz : m.blocks.size ≠ 0) (runtime : m.constantFloor = none) :
    put (parked m id t a n) (PointerLocal.addr m) (PointerLocal.filled id t a) (.ptr b) =
      parked m id t b n := by
  unfold parked
  rw [Method.put_pad (m := savedPtr m id t a)
    (parked.slot (n := 0) (id := id) (t := t) (a := a) nz runtime)]
  simp [put,savedPtr,PointerLocal.place,PointerLocal.addr,Array.setIfInBounds,Array.set_push]
  rfl

private theorem padded_local (n : Nat) :
    (Method.padded (savedPtr m id t a) n).leave = Method.padded m (n+1) := by
  let bs := m.blocks.push (some (PointerLocal.filled id t a))
  have f : (Object.holes bs n)[m.blocks.size]? = some (some (PointerLocal.filled id t a)) :=
    (Object.holes_at (by simp [bs] : m.blocks.size < bs.size) n).trans (by simp [bs])
  have eq : (Object.holes bs n).setIfInBounds m.blocks.size none =
      Object.holes m.blocks (n+1) := by
    clear f
    induction n with
    | zero => simp [Object.holes,bs,Array.setIfInBounds,Array.set_push]
    | succ n ih =>
      have lt : m.blocks.size < (Object.holes bs n).size := by
        simp [Object.holes_size,bs]; omega
      rw [Object.holes,Object.holes]
      simpa [Array.setIfInBounds,Array.set_push,lt,Nat.lt_succ_of_lt lt] using
        congrArg (fun arr => arr.push none) ih
  change Method.release ⟨Object.holes bs n,m.scopes⟩ m.blocks.size = _
  have positive : (Object.holes bs n).size ≠ 0 := by simp [Object.holes_size,bs]
  unfold Method.release
  simp only [f,Memory.expire]
  cases size : (Object.holes bs n).size with
  | zero => contradiction
  | succ r =>
    rw [Memory.retire,f]
    exact congrArg (fun blocks => Memory.mk blocks m.scopes) eq

theorem parked.leave :
    Stable p (.live (.leave :: k) vs (parked m id t a n))
      (.live k vs (Method.padded m (n+1))) := by
  have hp : SameInventory m (savedPtr m id t a) := PointerLocal.inventory rfl
  refine Stable.leave ?_ (padded_local n)
    ((hp.trans Method.pad_inventory).symm.trans Method.pad_inventory)
  have empty : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
  simp [Memory.actions,parked,Method.padded,savedPtr,PointerLocal.place,empty]

end Theseus.Framework
