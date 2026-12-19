import Theseus.Library.Dynamic.Storage

/-! Immediate success paths of ordinary int new and uninitialized int
new[]. Each successful expression puts exactly one fresh dynamic block
on the physical store and produces its base pointer. -/

namespace Theseus.Library.Dynamic
open Logic Logic.Indexed

variable {m : Memory} {arr : Bool} {i : Info} {e : Expr} {n : Nat}
  {x : Int} {p : Program} {k : Code} {vs : Stack}

def uninit (arr : Bool) (n : Nat) : Block :=
  {storage := .dynamic arr, size := n, ty := some .int, fill := .uninit, cells := ∅}

def scalar (x : Int) : Block :=
  {uninit false 1 with cells := (∅ : Std.TreeMap Nat Value).insert 0 (.num x)}

theorem uninit_allocated (arr : Bool) (n : Nat) (nz : m.blocks.size ≠ 0)
    (rt : m.constantFloor = none) :
    Allocated m (install m (uninit arr n)) arr n none := by
  refine ⟨rfl,rt,_,rfl,⟨nz,installed _ _,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_⟩
  intro j lt
  exact ⟨nz,installed _ _,lt,rfl,rfl,rfl,rfl,rfl,rt⟩

theorem scalar_allocated (x : Int) (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none) :
    Allocated m (install m (scalar x)) false 1 (some [x]) := by
  refine ⟨rfl,rt,_,rfl,⟨nz,installed _ _,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,?_⟩
  rintro (_|j) y h
  · cases Option.some.inj h
    exact ⟨nz,installed _ _,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt⟩
  · simp at h

theorem new_scalar (type : i.ty = .ptr .int) (arg : Eval p e m (.num x) m)
    (room : m.blocks.size < 2^31) :
    Eval p (.newObj i none (some e)) m (.ptr (addr m)) (install m (scalar x)) := by
  intro k vs
  refine To.step (u := .live (.eval e :: .alloc i true :: k) vs m) ?_ rfl ?_
  · change [State.live (newObjectCode i (some e) ++ k) vs m] = _
    simp [newObjectCode,type]
  refine (arg _ _).trans (Segment.one ?_ rfl)
  have limit := Nat.not_le.mpr room
  change [allocate i true k (.num x :: vs) m] = _
  simp [allocate,type,pop,Memory.alloc,Memory.reserve,limit,checked,Bind.bind,Except.bind,
    Pure.pure,Except.pure]
  exact ⟨rfl,rfl⟩

theorem new_scalar_uninit (type : i.ty = .ptr .int) (room : m.blocks.size < 2^31) :
    Eval p (.newObj i none none) m (.ptr (addr m)) (install m (uninit false 1)) := by
  intro k vs
  refine To.step (u := .live (.alloc i false :: k) vs m) ?_ rfl ?_
  · change [State.live (newObjectCode i none ++ k) vs m] = _
    simp [newObjectCode,type]
  refine Segment.one ?_ rfl
  have limit := Nat.not_le.mpr room
  change [allocate i false k vs m] = _
  simp [allocate,type,Memory.alloc,Memory.reserve,limit,checked,Bind.bind,Except.bind,
    Pure.pure,Except.pure]
  exact ⟨rfl,rfl⟩

/-- An ordinary value destination does not immediately resume a suspended
throw. This matters for the machine's unwinding check on array allocation. -/
def Normal (k : Code) : Prop := ∀ ex rest, k ≠ .propagate ex :: rest

theorem Normal.enter {k : Code} (normal : Normal k) (vs : Stack) (m : Memory) :
    enterUnwind (.live k vs m) = .live k vs m := by
  apply exceptionEntry_iff.mp
  apply ExceptionEntry.proceed
  intro active
  cases active
  exact normal _ _ rfl

theorem new_uninit (type : i.ty = .ptr .int) (bound : Eval p e m (.num n) m)
    (room : m.blocks.size < 2^31) (size : n < 2^32) (normal : Normal k) :
    To p (.live (.eval (.newObj i (some e) none) :: k) vs m)
      (.live k (.ptr (addr m) :: vs) (install m (uninit true n))) := by
  refine To.step (u := .live (.eval e :: .allocateArray i none :: k) vs m) rfl rfl ?_
  refine (bound _ _).trans (Segment.one ?_ rfl)
  change [enterUnwind (allocateArray i k m (arrayRequest i none) (.num n :: vs))] = _
  have req : arrayRequest i none = .ok (.uninitialized .int) := by
    simp only [arrayRequest,type]; rfl
  have valid : m.alloc true n [] .uninit (some .int) =
      .ok (install m (uninit true n),.ptr (addr m)) := by
    have limit : ¬ (4294967296 ≤ n ∨ 2147483648 ≤ m.blocks.size) :=
      not_or_intro (Nat.not_le.mpr size) (Nat.not_le.mpr room)
    simp [Memory.alloc,Memory.reserve,limit,Bind.bind,Except.bind,Pure.pure,Except.pure]
    exact ⟨rfl,rfl⟩
  rw [req,allocateArray,ite_eq_right (by simp [ArrayRequest.count]),Int.toNat_natCast,
    beginAllocation,valid]
  exact congrArg (fun s => [s]) (normal.enter _ _)

end Theseus.Library.Dynamic
