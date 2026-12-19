import Theseus.Library.Method

/-! Retired slots appended by nested calls keep the address space
monotone. Previously live scalar slots remain readable and writable. -/
namespace Theseus.Library.Method
open Logic Logic.Indexed

variable {m : Memory} {arg : Arg} {cls : String} {d a : Addr} {b : Block}
  {g count more : Nat} {t : Ty} {v w : Value}

theorem padded_size :
    (padded m count).blocks.size = m.blocks.size + count := Object.holes_size _ _

theorem frame_size :
    (frame cls a arg m).blocks.size = m.blocks.size + arg.cost := by
  cases arg <;> simp [frame,Arg.attach,Arg.cost,Nat.add_assoc]

theorem padded_add :
    padded (padded m count) more = padded m (count+more) := by
  induction more with
  | zero => rfl
  | succ n ih =>
    exact congrArg (fun old => {old with blocks := old.blocks.push none}) ih

theorem slot_pad (h : Slot m d b g t .live v) :
    Slot (padded m count) d b g t .live v :=
  h.transport (Object.holes_at (Array.getElem?_eq_some_iff.mp h.present).choose count) h.runtime

theorem put_pad (h : Slot m d b g t .live v) :
    put (padded m count) d b w = padded (put m d b w) count := by
  induction count with
  | zero => rfl
  | succ count ih =>
    have lt := (Array.getElem?_eq_some_iff.mp h.present).choose
    have lt' : d.block < (Object.holes m.blocks count).size := by rw [Object.holes_size]; omega
    have eq := congrArg Memory.blocks ih
    simp only [put,padded,Array.setIfInBounds,lt,lt',↓reduceDIte] at eq
    simp [put,padded,Object.holes,Array.setIfInBounds,Array.set_push,lt,lt',
      Nat.lt_succ_of_lt lt',eq]

theorem put_inside (h : Slot m d b g t .live v) :
    put (padded (body cls a arg m) count) d b w =
      padded (body cls a arg (put m d b w)) count := by
  rw [put_pad (slot h),put_body h]

theorem readThis {p : Program} {i j : Info} (distinct : arg.distinct)
    (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none) :
    let mid := padded (body cls a arg m) count
    Eval p (.cast i "LValueToRValue" (.var j "this")) mid (.ptr a) mid := by
  intro mid
  let d : Addr := ⟨m.blocks.size,0⟩
  have name : mid.lookup "this" = .ok (.loc d) := by
    cases arg <;> simp only [Arg.distinct] at distinct
    · rfl
    all_goals
      simp [mid,padded,frame,scope,Arg.names,Memory.enter,Memory.lookup,List.findSome?,List.lookup,
        beq_eq_false_iff_ne.mpr (Ne.symm distinct)]
      rfl
  have h : Slot (body cls a arg m) d (self cls a) 0 (.ptr (.record cls)) .live (.ptr a) :=
    ⟨nz,by cases arg <;> simp [d,frame,Memory.enter,Arg.attach,Array.getElem?_push],
      Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,runtime rt⟩
  exact eval_read (Eval.var name) (slot_pad h) (by intro eq; cases eq)

end Theseus.Library.Method
