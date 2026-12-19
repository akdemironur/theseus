import Theseus.Library.Dynamic.Array
import Theseus.Library.Dynamic.Delete

/-! Value-initialized pointer arrays. All slots in the allocation
are live and null on publication. No pointee is created by new[]. -/
namespace Theseus.Library.Dynamic.PointerArray
open Logic Logic.Indexed

variable {m start : Memory} {p : Program} {i ai : Info} {e : Expr}
  {t : Ty} {n k j : Nat} {b : Block}

def reserved (t : Ty) (n : Nat) : Block :=
  {storage := .dynamic true, ty := some (.ptr t), phase := .constructing, size := n,
    scalarPrefix := some 0, fill := .uninit, cells := ∅}

def empty (t : Ty) (n : Nat) : Block :=
  {storage := .dynamic true, ty := some (.ptr t), size := n, fill := .ptr .null, cells := ∅}

private theorem reflTy (u : Ty) : (u == u) = true := by
  induction u with
  | ptr _ ih => exact ih
  | array t n ih =>
    change ((t == t) && (n == n)) = true
    simp [ih]
  | record x => exact beq_self_eq_true x
  | _ => rfl

theorem reserve (scope : Scoped m) (room : m.blocks.size < 2^31) (size : n < 2^32) :
    m.reserveScalarArray (.ptr t) n = .ok (staged m (reserved t n),addr m) := by
  have limit : ¬ (4294967296 ≤ n ∨ 2147483648 ≤ m.blocks.size) :=
    not_or_intro (Nat.not_le.mpr size) (Nat.not_le.mpr room)
  obtain ⟨s,rest,sc,_⟩ := scope
  simp [Memory.reserveScalarArray,Memory.reserve,Memory.scalarElement,limit,sc,
    Bind.bind,Except.bind,Pure.pure,Except.pure,staged]
  exact ⟨rfl,rfl⟩

theorem fill (nz : m.blocks.size ≠ 0) :
    (staged m (reserved t n)).fillScalarTail (addr m) 0 (.ptr .null) =
      .ok (staged m (empty t n)) := by
  simp [Memory.fillScalarTail,Memory.storageAt,addr,nz,reserved,empty,staged,install,
    Memory.scalarElement,Bind.bind,Except.bind,Pure.pure,Except.pure,Array.setIfInBounds,Array.set_push]
  rfl

theorem publish (scope : Scoped m) (nz : m.blocks.size ≠ 0) :
    (staged m (empty t n)).releaseScalarArray (addr m) =
      .ok (install m (empty t n)) := by
  obtain ⟨s,rest,sc,absent⟩ := scope
  have filter : s.owned.filter (· != m.blocks.size) = s.owned := by
    apply List.filter_eq_self.mpr
    intro a mem
    exact bne_iff_ne.mpr (fun eq => absent (eq ▸ mem))
  simp [Memory.releaseScalarArray,Memory.storageAt,addr,nz,empty,staged,install,
    Memory.scalarElement,sc,filter,Bind.bind,Except.bind,Pure.pure,Except.pure]
  exact ⟨rfl,rfl⟩

theorem allocate (type : i.ty = .ptr (.ptr t)) (bound : Eval p e m (.num n) m)
    (elem : ai.ty = .array (.ptr t) k) (scope : Scoped m) (nz : m.blocks.size ≠ 0)
    (room : m.blocks.size < 2^31) (size : n < 2^32) :
    Eval p (.newObj i (some e) (some (.initList ai []))) m
      (.ptr (addr m)) (install m (empty t n)) := by
  intro rest vs
  let init := some (Expr.initList ai [])
  let tail := Instr.publishArray i (addr m) :: rest
  refine To.step (u := .live (.eval e :: .allocateArray i init :: rest) vs m) rfl rfl ?_
  refine (bound _ _).trans ?_
  refine To.step (u := .live (.fillTail i (addr m) 0 (.ptr t) :: tail) vs
    (staged m (reserved t n))) ?_ rfl ?_
  · change [enterUnwind (allocateArray i rest m (arrayRequest i init) (.num n :: vs))] = _
    have req : arrayRequest i init = .ok (.scalars (.ptr t) []) := by
      simp only [init,arrayRequest,type,Expr.info,elem,reflTy]
      rfl
    have le : ¬ (n : Int) < (ArrayRequest.scalars (.ptr t) []).count := by
      simp [ArrayRequest.count]
    rw [req,allocateArray,ite_eq_right le,Int.toNat_natCast,beginAllocation,reserve scope room size]
    rfl
  refine To.step (u := .live tail vs (staged m (empty t n))) ?_ rfl ?_
  · change [finishTail i (addr m) 0 (.ptr .null) tail vs (staged m (reserved t n))] = _
    rw [finishTail,fill nz]
  refine Segment.one ?_ rfl
  change [publishArray i (addr m) rest vs (staged m (empty t n))] = _
  rw [publishArray,publish scope nz]

theorem allocation (nz : m.blocks.size ≠ 0) :
    Allocation (install m (empty t n)) m.blocks.size (empty t n) (.dynamic true) (.ptr t) n :=
  ⟨nz,installed _ _,rfl,rfl,rfl⟩

theorem plain (t : Ty) (n : Nat) : Plain (empty t n) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem slot (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none) (lt : j < n) :
    Slot (install m (empty t n)) ⟨m.blocks.size,j⟩ (empty t n) 0 (.ptr t) .live (.ptr .null) :=
  ⟨nz,installed _ _,lt,rfl,rfl,rfl,rfl,trivial,rt⟩

theorem delete (ptr : Eval p e start (.ptr ⟨j,0⟩) m)
    (a : Allocation m j b (.dynamic true) (.ptr t) n) (simple : Plain b) :
    Eval p (.deleteObj i true e) start .unit (released m j) := by
  intro rest vs
  exact To.step rfl rfl ((ptr _ _).trans (free_typed a simple (by simp)))

end Theseus.Library.Dynamic.PointerArray
