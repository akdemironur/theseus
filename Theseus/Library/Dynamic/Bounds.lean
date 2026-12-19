import Theseus.Library.Dynamic.Array

/-! Length checks precede initialization. Success within machine bounds,
a bad array bound, and the model's finite capacity are distinct cases.
The abstract allocator has no environmental allocation failure branch. -/

namespace Theseus.Library.Dynamic
open Logic Logic.Indexed

variable {m : Memory} {p : Program} {i : Info} {bound : Expr} {init : Option Expr}
  {request : ArrayRequest} {n : Nat} {z : Int} {k : Code} {vs : Stack}

def exceptionBlock : Block :=
  {storage := .exception, ty := some lengthExceptionTy, size := 1, fill := .uninit, cells := ∅}

def exception (m : Memory) : ExceptionObject := ⟨lengthExceptionTy,.loc (addr m)⟩

theorem length_exception (room : m.blocks.size < 2^31) :
    m.newLengthException = .ok (install m exceptionBlock,.loc (addr m)) := by
  simp [Memory.newLengthException,Memory.reserve,Nat.not_le.mpr room,
    Bind.bind,Except.bind,Pure.pure,Except.pure]
  exact ⟨rfl,rfl⟩

theorem invalid_length (value : Eval p bound m (.num z) m)
    (checkedInit : arrayRequest i init = .ok request)
    (short : z < (request.count : Int)) (rt : m.constantFloor = none)
    (room : m.blocks.size < 2^31) :
    To p (.live (.eval (.newObj i (some bound) init) :: k) vs m)
      (enterUnwind (.live (.propagate (exception m) :: k) vs (install m exceptionBlock))) := by
  refine To.step (u := .live (.eval bound :: .allocateArray i init :: k) vs m) rfl rfl ?_
  refine (value _ _).trans (Segment.one ?_ ?_)
  · change [enterUnwind (allocateArray i k m (arrayRequest i init) (.num z :: vs))] = _
    have runtime : m.inConstant = false := by simp [Memory.inConstant,rt]
    rw [checkedInit,short_array_throws short runtime (length_exception room)]
    rfl
  · rfl

theorem invalid_throws (value : Eval p bound m (.num z) m)
    (checkedInit : arrayRequest i init = .ok request)
    (short : z < (request.count : Int)) (rt : m.constantFloor = none)
    (room : m.blocks.size < 2^31) (safe : ¬ EscapesCleanup (exception m) k) :
    To p (.live (.eval (.newObj i (some bound) init) :: k) vs m)
      (.live (.propagate (exception m) :: k) vs (install m exceptionBlock)) := by
  have path := invalid_length (k := k) (vs := vs) value checkedInit short rt room
  have no : ¬ EscapingThrow (.live (.propagate (exception m) :: k) vs (install m exceptionBlock)) :=
    fun h => by cases h; contradiction
  rw [exceptionEntry_iff.mp (.proceed no)] at path
  exact path

theorem cutoff (type : i.ty = .ptr .int) (value : Eval p bound m (.num n) m)
    (limit : 2^32 ≤ n ∨ 2^31 ≤ m.blocks.size) :
    To p (.live (.eval (.newObj i (some bound) none) :: k) vs m)
      (checked i (.error (.unsupported "abstract allocation limit"))) := by
  refine To.step (u := .live (.eval bound :: .allocateArray i none :: k) vs m) rfl rfl ?_
  refine (value _ _).trans (Segment.one ?_ rfl)
  change [enterUnwind (allocateArray i k m (arrayRequest i none) (.num n :: vs))] = _
  have req : arrayRequest i none = .ok (.uninitialized .int) := by
    simp only [arrayRequest,type]; rfl
  have full : m.alloc true n [] .uninit (some .int) =
      .error (.unsupported "abstract allocation limit") := by
    have lim : 4294967296 ≤ n ∨ 2147483648 ≤ m.blocks.size := limit
    simp [Memory.alloc,Memory.reserve,lim,Bind.bind,Except.bind]
    rfl
  rw [req,allocateArray,ite_eq_right (by simp [ArrayRequest.count]),Int.toNat_natCast,
    beginAllocation,full]
  rfl

theorem rollback (scope : Scoped m) (j : Nat) (cells : Automatic.Map) :
    (staged m (building n j cells)).leave.blocks[m.blocks.size]? = some none := by
  obtain ⟨s,rest,sc,_⟩ := scope
  refine Memory.leave_dynamic_array (s := {s with owned := m.blocks.size :: s.owned})
    (rest := rest) ?_ List.mem_cons_self (b := building n j cells) (installed m _) rfl
  simp [staged,sc]

end Theseus.Library.Dynamic
