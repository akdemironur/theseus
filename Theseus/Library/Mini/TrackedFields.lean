import Theseus.Library.Mini.TrackedStorage

/-! Both constructors initialize the same pair of fields. The first
argument may be an ordinary integer or a reference to a tracked source.
A referenced source can be automatic or dynamically allocated. -/
namespace Theseus.Library.Mini.Tracked
open Logic Logic.Indexed

inductive Origin
  | direct
  | ref (id : String) (src : Item)

namespace Build

variable {place : Placement}

def frame (f : Build place) (o : Origin) (n : Nat) : Memory :=
  match o with
  | .ref id src => Method.frame trackedCls f.x.loc (.record id trackedCls src.loc) (f.stage n)
  | .direct =>
    let mem := Method.frame trackedCls f.x.loc (.val "d3" f.value) (f.stage n)
    let sc := Method.scope (.val "d3" f.value) (f.stage n).blocks.size
    ⟨mem.blocks,{sc with names := ("d4",f.q.loc) :: sc.names} :: (f.stage n).scopes⟩

variable {f : Build place} {p : Program} {o : Origin} {y : Item} {id : String}

theorem frame_prior (n : Nat) (j : Nat) (lt : j < f.m.blocks.size) :
    (f.frame o n).blocks[j]? = f.m.blocks[j]? := by
  have bound : j < (f.stage n).blocks.size := by rw [size]; omega
  cases o
  · exact (Method.prior (cls := trackedCls) (a := f.x.loc) (arg := .val "d3" f.value) bound).trans
      (f.prior n j lt)
  · rename_i id src
    exact (Method.prior (cls := trackedCls) (a := f.x.loc) (arg := .record id trackedCls src.loc) bound).trans
      (f.prior n j lt)

theorem frame_runtime (n : Nat) (rt : f.m.constantFloor = none) :
    (f.frame o n).constantFloor = none := by cases o <;> exact rt

theorem source (n : Nat) (h : Members f.m f.q y) : Members (f.frame o n) f.q y :=
  h.transport (fun j _ lt => frame_prior n j lt) (frame_runtime n h.plan.runtime)

theorem root (n : Nat) (nz : f.x.root ≠ 0) (rt : f.m.constantFloor = none) :
    Method.Direct (f.frame o n) f.x.loc f.building trackedCls := by
  cases o with
  | direct =>
    exact (f.direct n nz rt).transport
      (Method.prior (arg := .val "d3" f.value) (cls := trackedCls) (a := f.x.loc)
        (Array.getElem?_eq_some_iff.mp (f.direct n nz rt).present).choose) rt
  | ref id src =>
    exact (f.direct n nz rt).transport
      (Method.prior (arg := .record id trackedCls src.loc) (cls := trackedCls) (a := f.x.loc)
        (Array.getElem?_eq_some_iff.mp (f.direct n nz rt).present).choose) rt

theorem owner (n : Nat) (nz : f.x.root ≠ 0) (rt : f.m.constantFloor = none)
    (proper : ∀ i src, o = .ref i src → i ≠ "this") :
    fieldOwner (f.frame o n) none = .ok (.loc f.x.loc) := by
  let a : Addr := ⟨(f.stage n).blocks.size,0⟩
  let m := f.frame o n
  have lookup : m.lookup "this" = .ok (.loc a) := by
    cases o with
    | direct => rfl
    | ref id src =>
      have ne := (proper id src rfl).symm
      simp [m,frame,Method.frame,Method.scope,Method.Arg.names,Memory.lookup,
        List.lookup,-size,beq_eq_false_iff_ne.mpr ne]
      rfl
  have self : m.blocks[a.block]? = some (some (Method.self trackedCls f.x.loc)) := by
    cases o <;> simp [m,frame,Method.frame,Method.Arg.attach,a,-size,Array.getElem?_push]
  have load : m.load (.loc a) = .ok (.ptr f.x.loc) := by
    have pos : a.block ≠ 0 := by simp [a]
    simp only [Memory.load,Memory.element,Memory.storageAt,pos,self,↓reduceIte]
    rfl
  have obj : m.element f.x.loc = .ok f.building := (root n nz rt).element
  change fieldOwner m none = _
  simp only [fieldOwner,lookup,load,Memory.deref,obj,Bind.bind,Except.bind]
  rfl

theorem write_value (nz : f.x.root ≠ 0) (rt : f.m.constantFloor = none) :
    (f.frame o 0).initField (.loc f.x.loc) Source.value (.num f.value) = .ok (f.frame o 1) := by
  have select := (root (o := o) 0 nz rt).member (id := "d5") (d := f.x.payload)
    (f := ⟨"d5",false,some f.x.payload,0⟩) rfl rfl
  have present : (f.frame o 0).blocks[f.x.payload.block]? = some (some (f.pending 0 .int)) := by
    cases o <;> simp only [frame,Method.frame,Method.Arg.attach,stage,blocks,x,
      Item.payload,Array.getElem?_push,Array.size_push]
    all_goals repeat' first | rfl | omega | split
  have element : (f.frame o 0).element f.x.payload = .ok (f.pending 0 .int) := by
    simp only [Memory.element,Memory.storageAt,present,
      show f.x.payload.block ≠ 0 from Nat.succ_ne_zero _,↓reduceIte]
    rfl
  have init : (f.frame o 0).initScalar f.x.payload (.num f.value) = .ok (f.frame o 1) := by
    simp only [Memory.initScalar,element,Bind.bind,Except.bind,Pure.pure,Except.pure]
    have ok : f.x.payload.index = 0 ∧ (f.pending 0 .int).size = 1 ∧
        (f.pending 0 .int).phase = .reserved ∧ (f.pending 0 .int).scalarPrefix = none :=
      ⟨rfl,rfl,rfl,rfl⟩
    rw [ite_eq_left ok]
    cases o <;> simp (disch := omega) [frame,Method.frame,Method.Arg.attach,stage,blocks,
      Item.payload,x,Array.setIfInBounds,Array.set_push,Nat.add_assoc] <;> rfl
  simp only [Memory.initField,Source.value,select,init,Bind.bind,Except.bind]
  rfl

theorem write_plan (nz : f.x.root ≠ 0) (rt : f.m.constantFloor = none) :
    (f.frame o 1).initField (.loc f.x.loc) Source.itemPlan (.ptr f.q.loc) = .ok (f.frame o 2) := by
  have select := (root (o := o) 1 nz rt).member (id := "d6") (d := f.x.plan)
    (f := ⟨"d6",false,some f.x.plan,8⟩) rfl rfl
  have present : (f.frame o 1).blocks[f.x.plan.block]? = some (some (f.pending 8 planPtr)) := by
    cases o <;> simp only [frame,Method.frame,Method.Arg.attach,stage,blocks,x,
      Item.plan,Array.getElem?_push,Array.size_push]
    all_goals repeat' first | rfl | omega | split
  have element : (f.frame o 1).element f.x.plan = .ok (f.pending 8 planPtr) := by
    simp only [Memory.element,Memory.storageAt,present,
      show f.x.plan.block ≠ 0 from Nat.succ_ne_zero _,↓reduceIte]
    rfl
  have init : (f.frame o 1).initScalar f.x.plan (.ptr f.q.loc) = .ok (f.frame o 2) := by
    simp only [Memory.initScalar,element,Bind.bind,Except.bind,Pure.pure,Except.pure]
    have ok : f.x.plan.index = 0 ∧ (f.pending 8 planPtr).size = 1 ∧
        (f.pending 8 planPtr).phase = .reserved ∧ (f.pending 8 planPtr).scalarPrefix = none :=
      ⟨rfl,rfl,rfl,rfl⟩
    rw [ite_eq_left ok]
    cases o <;> simp (disch := omega) [frame,Method.frame,Method.Arg.attach,stage,blocks,
      Item.plan,x,Array.setIfInBounds,Array.set_push,Nat.add_assoc] <;> rfl
  simp only [Memory.initField,Source.itemPlan,select,init,Bind.bind,Except.bind]
  rfl

end Build
end Theseus.Library.Mini.Tracked
