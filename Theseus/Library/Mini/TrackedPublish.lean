import Theseus.Library.LocalDestroy
import Theseus.Library.Mini.TrackedLaunch

/-! Register after successful construction, then transfer the completed
object out of its temporary scope. The three fresh live blocks are followed by
the private slots retired by this particular constructor. -/
namespace Theseus.Library.Mini.Tracked.Build
open Logic Logic.Indexed

variable {p : Program} {f : Build} {i : Info} {k : Code} {vs : Stack}
  {e arg : Expr} {s t : String} {b : Budget}

theorem register (f : Build) {count : Nat} :
    (f.complete count).onExit trackedDtorName (.loc f.x.loc) = (f.registered count) := by
  have present : (f.complete count).blocks[f.x.root]? = some (some f.building) := by
    change (Object.holes (f.blocks f.building 2) count)[f.x.root]? = _
    rw [Object.holes_at (by simp [blocks,x]; omega)]
    simp only [blocks,x,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  simp only [Memory.onExit,Memory.markLive,Item.loc,present,
    show (f.complete count).scopes = f.owned :: f.m.scopes from rfl]
  change Memory.mk ((f.complete count).blocks.setIfInBounds f.x.root (some f.temporary))
    (Memory.schedule f.owned f.x.loc trackedDtorName :: f.m.scopes) = _
  simp only [complete,Method.padded,stage,registered]
  rw [LocalRetire.set_holes (by simp [blocks,x]; omega)]
  simp [blocks,x,Array.setIfInBounds,Array.set_push,Nat.add_assoc]

theorem transfer {count : Nat} (nz : f.x.root ≠ 0) :
    (f.registered count).toHeap (.loc f.x.loc) = .ok ((f.allocated count).enter,.ptr f.x.loc) := by
  let slot : Memory.ResultSlot :=
    ⟨f.x.loc,f.temporary,Memory.schedule f.owned f.x.loc trackedDtorName,f.m.scopes,trackedDtorName⟩
  have present : (f.registered count).blocks[f.x.root]? = some (some f.temporary) := by
    change (Object.holes (f.blocks f.temporary 2) count)[f.x.root]? = _
    rw [Object.holes_at (by simp [blocks,x]; omega)]
    simp only [blocks,x,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  have equal : (f.x.loc == f.x.loc) = true := by
    change (f.x.root == f.x.root && true) = true
    simp
  have ok : Memory.Completed (f.registered count) (.loc f.x.loc) slot := by
    refine ⟨rfl,rfl,present,nz,rfl,rfl,rfl,rfl,rfl,.head _,?_⟩
    simp [slot,Memory.schedule,Memory.exitsAt,equal,owned]
  have detached : slot.detach = {} := by
    simp [slot,Memory.ResultSlot.detach,Memory.schedule,Memory.exitsAt,owned,Item.loc]
    exact equal
  have changeRoot : (f.registered count).transfer slot (.dynamic false) = (f.allocated count).enter := by
    unfold Memory.transfer
    rw [detached]
    change Memory.mk ((f.registered count).blocks.setIfInBounds f.x.root (some (f.x.header .live)))
      ({} :: f.m.scopes) = _
    simp only [registered,allocated,Memory.enter]
    rw [LocalRetire.set_holes (by simp [blocks,x]; omega)]
    simp [blocks,x,Array.setIfInBounds,Array.set_push,Nat.add_assoc]
  simp only [Memory.toHeap,Memory.completed_iff.mpr ok,changeRoot]
  rfl

theorem finish {count : Nat} (nz : f.x.root ≠ 0) :
    To p (.live (f.publish i k) vs (f.complete count))
      (.live k (.ptr f.x.loc :: vs) (f.allocated count).enter) := by
  refine (To.register trackedDtorName (.loc f.x.loc)).trans ?_
  rw [register]
  refine Segment.one ?_ rfl
  change [heapObject i k (.loc f.x.loc :: vs) (f.registered count)] = _
  simp [heapObject,pop,transfer nz,Bind.bind,Except.bind,Pure.pure,Except.pure,checked]

theorem new_value (link : Header.Linked library p) (plan : PlanAt f.m f.q b)
    (room : f.x.root + 5 ≤ 2^31)
    (read : Eval p e f.m.enter (.num f.value) f.m.enter)
    (ref : Eval p arg f.m.enter (.loc f.q.loc) f.m.enter) :
    Eval p (.newObj (⟨ptrTy,.prvalue,s⟩ : Info) none
      (some (.construct (⟨trackedTy,.prvalue,t⟩ : Info) trackedCtorName [e,arg])))
      f.m.enter (.ptr f.x.loc) f.allocated.enter := by
  intro k vs
  let i := (⟨ptrTy,.prvalue,s⟩ : Info)
  refine To.step rfl rfl ((direct_start (i := i) (s := t) link plan room read ref).trans ?_)
  refine (direct_fields plan _ _).trans ?_
  refine To.step (u := .live (.leave :: .barrier :: .drop :: f.publish i k)
    (.unit :: vs) (f.frame .direct 2)) rfl rfl ?_
  refine (To.leave ?_).trans ?_
  · have empty : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
    simp [Memory.actions,frame,Method.scope,empty]
  have leave : (f.frame .direct 2).leave = f.complete := by
    change (Method.frame trackedCls f.x.loc (.val "d3" f.value) (f.stage 2)).leave = _
    exact Method.leave_eq
  rw [leave]
  refine To.step (u := .live (.drop :: f.publish i k) (.unit :: vs) f.complete) rfl rfl ?_
  exact To.step rfl rfl (finish (positive plan))

theorem earlier (f : Build) (j : Nat) (lt : j < f.m.blocks.size) (count : Nat := 2) :
    (f.allocated count).blocks[j]? = f.m.blocks[j]? := by
  simp only [allocated]
  rw [Object.holes_at (by simp [blocks]; omega)]
  simp only [blocks,Array.getElem?_push,Array.size_push]
  repeat' first | rfl | omega | split

@[simp] theorem extent (f : Build) : f.allocated.blocks.size = f.m.blocks.size+5 := by
  simp [allocated,blocks,Object.holes]

theorem ready (nz : f.x.root ≠ 0) (rt : f.m.constantFloor = none) (count : Nat := 2) :
    ItemAt (f.allocated count) f.q f.x := by
  have a : Slot (f.allocated count) f.x.payload (OneField.member f.x.root 0 .int (.num f.x.value))
      0 .int .live (.num f.x.value) := by
    refine ⟨Nat.succ_ne_zero _,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt⟩
    simp only [allocated]
    rw [Object.holes_at (by simp [blocks,x,Item.payload])]
    simp only [blocks,x,Item.payload,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  have d : Slot (f.allocated count) f.x.plan (OneField.member f.x.root 8 planPtr (.ptr f.q.loc))
      0 planPtr .live (.ptr f.q.loc) := by
    refine ⟨Nat.succ_ne_zero _,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt⟩
    simp only [allocated]
    rw [Object.holes_at (by simp [blocks,x,Item.plan])]
    simp only [blocks,x,Item.plan,Array.getElem?_push,Array.size_push]
    rfl
  refine ⟨⟨⟨nz,?_,Nat.zero_lt_one,rfl,.inl rfl,rfl,rfl,rfl,rt⟩,⟨_,a.present⟩,
     ⟨_,d.present⟩⟩,a,d⟩
  simp only [allocated]
  rw [Object.holes_at (by simp [blocks,x,Item.loc]; omega)]
  simp only [blocks,x,Item.loc,Array.getElem?_push,Array.size_push]
  repeat' first | rfl | omega | split

end Theseus.Library.Mini.Tracked.Build
