import Theseus.Library.IntList.NodeFields

/-! End the parameter lifetimes, register completed construction, then
transfer the node and detach it from the temporary scope. -/
namespace Theseus.Library
open Logic Logic.Indexed

theorem Method.retire_three {m : Memory} {scope : Scope} {t u r : Ty} {x y z : Value}
    (owned : scope.owned = [m.blocks.size+2,m.blocks.size+1,m.blocks.size]) :
    (Memory.mk (((m.blocks.push (some (Method.param t x))).push
      (some (Method.param u y))).push (some (Method.param r z))) (scope :: m.scopes)).leave =
      Method.padded m 3 := by
  let before := Memory.mk (((m.blocks.push (some (Method.param t x))).push
    (some (Method.param u y))).push (some (Method.param r z))) m.scopes
  let drop := fun (m : Memory) (j : Nat) => {m with blocks := m.blocks.setIfInBounds j none}
  let second := drop before (m.blocks.size+2)
  let last := drop second (m.blocks.size+1)
  have a : before.blocks[m.blocks.size+2]? = some (some (Method.param r z)) := by
    simp only [before,Array.getElem?_push,Array.size_push]; rfl
  have b : second.blocks[m.blocks.size+1]? = some (some (Method.param u y)) := by
    simp only [second,drop,Array.getElem?_setIfInBounds_ne (by omega : m.blocks.size+2 ≠ m.blocks.size+1),
      before,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  have c : last.blocks[m.blocks.size]? = some (some (Method.param t x)) := by
    simp only [last,second,drop,Array.getElem?_setIfInBounds_ne (by omega : m.blocks.size+1 ≠ m.blocks.size),
      Array.getElem?_setIfInBounds_ne (by omega : m.blocks.size+2 ≠ m.blocks.size),before,
      Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  simp only [Memory.leave,owned,List.foldl_cons,List.foldl_nil]
  change Method.release (Method.release (Method.release before (m.blocks.size+2))
    (m.blocks.size+1)) m.blocks.size = _
  rw [Method.release_param a]
  change Method.release (Method.release second (m.blocks.size+1)) m.blocks.size = _
  rw [Method.release_param b]
  change Method.release last m.blocks.size = _
  rw [Method.release_param c]
  simp (disch := omega) [Method.padded,Object.holes,last,second,drop,before,Array.setIfInBounds,
    Array.set_push,Nat.add_assoc]

namespace IntList.Build
variable {f : Build} {p : Program}

theorem retire (f : Build) : (f.stage 2).leave = f.complete := by
  let m := Memory.mk (f.blocks f.building 2) (f.owned :: f.mem.scopes)
  have size : m.blocks.size = f.node.root + 3 := by simp [m,blocks,node]
  exact Method.retire_three (m := m) (scope := f.params)
    (t := .ptr nodeTy) (u := .int) (r := ptrTy)
    (x := .ptr f.node.loc) (y := .num f.value) (z := .ptr f.tail) (by rw [size]; rfl)

theorem register (f : Build) :
    f.complete.onExit "" (.loc f.node.loc) = f.registered := by
  have present : f.complete.blocks[f.node.root]? = some (some f.building) := by
    simp only [complete,Object.holes,blocks,node,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  simp only [Memory.onExit,Memory.markLive,Node.loc,present,
    show f.complete.scopes = f.owned :: f.mem.scopes from rfl]
  change Memory.mk (f.complete.blocks.setIfInBounds f.node.root (some f.temporary))
    (Memory.schedule f.owned f.node.loc "" :: f.mem.scopes) = _
  simp [complete,registered,Object.holes,blocks,node,Array.setIfInBounds,Array.set_push,Nat.add_assoc]

theorem transfer (nz : f.node.root ≠ 0) :
    f.registered.toHeap (.loc f.node.loc) = .ok (f.allocated.enter,.ptr f.node.loc) := by
  let slot : Memory.ResultSlot :=
    ⟨f.node.loc,f.temporary,Memory.schedule f.owned f.node.loc "",f.mem.scopes,""⟩
  have present : f.registered.blocks[f.node.root]? = some (some f.temporary) := by
    simp only [registered,Object.holes,blocks,node,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  have equal : (f.node.loc == f.node.loc) = true := by
    change (f.node.root == f.node.root && true) = true
    simp
  have ok : Memory.Completed f.registered (.loc f.node.loc) slot := by
    refine ⟨rfl,rfl,present,nz,rfl,rfl,rfl,rfl,rfl,.head _,?_⟩
    simp [slot,Memory.schedule,Memory.exitsAt,equal,owned]
  have detached : slot.detach = {} := by
    simp [slot,Memory.ResultSlot.detach,Memory.schedule,Memory.exitsAt,owned,Node.loc]
    exact equal
  have changeRoot : f.registered.transfer slot (.dynamic false) = f.allocated.enter := by
    unfold Memory.transfer
    rw [detached]
    change Memory.mk (f.registered.blocks.setIfInBounds f.node.root (some f.node.header))
      ({} :: f.mem.scopes) = _
    simp [registered,allocated,Memory.enter,Object.holes,blocks,node,Array.setIfInBounds,
      Array.set_push,Nat.add_assoc]
  simp only [Memory.toHeap,Memory.completed_iff.mpr ok,changeRoot]
  rfl

theorem make (link : Header.Linked library p) (nz : f.node.root ≠ 0)
    (rt : f.mem.constantFloor = none) (space : f.node.root + 6 ≤ 2^31)
    (x : Eval p (Source.readVar "17:28" "d5" .int) f.mem.enter (.num f.value) f.mem.enter)
    (tail : Eval p (Source.read "17:35") f.mem.enter (.ptr f.tail) f.mem.enter) :
    Eval p Source.makeNode f.mem.enter (.ptr f.node.loc) f.allocated.enter := by
  intro k vs
  refine To.step (u := .live (.eval (.construct (Source.info "17:16" nodeTy) nodeCtorName
      [Source.readVar "17:28" "d5" .int,Source.read "17:35"]) ::
      .heapObject (Source.info "17:12") :: k) vs f.mem.enter) rfl rfl ?_
  refine (Initializer.two x tail (launch link nz rt space k vs)).trans ?_
  refine (init nz rt (p := p) (f.continuation k) vs).trans ?_
  refine To.step (u := .live (.leave :: .barrier :: .drop :: f.afterCtor k)
    (.unit :: vs) (f.stage 2)) rfl rfl ?_
  refine (To.leave ?_).trans ?_
  · have empty : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
    simp [Memory.actions,stage,params,empty]
  rw [retire]
  refine barrier.trans ?_
  refine To.step (u := .live (f.afterCtor k) vs f.complete) rfl rfl ?_
  refine (To.register "" (.loc f.node.loc)).trans ?_
  rw [register]
  refine Segment.one ?_ rfl
  change [heapObject (Source.info "17:12") k (.loc f.node.loc :: vs) f.registered] = _
  simp [heapObject,pop,transfer nz,Bind.bind,Except.bind,Pure.pure,Except.pure,checked]

end IntList.Build
end Theseus.Library
