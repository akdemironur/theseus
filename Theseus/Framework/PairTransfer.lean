import Theseus.Framework.PairFields

/-! Retire the three automatic slots, complete the record, register it
    and transfer the temporary object to dynamic storage. -/
namespace Theseus.Framework.Pair
open Library Logic Logic.Indexed

theorem retireThree {m : Memory} {scope : Scope} {t u r : Ty} {x y z : Value}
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

namespace Allocation
variable {f : Allocation} {p : Program}

theorem retire (f : Allocation) : (f.stage 2).leave = f.complete := by
  let m := Memory.mk (f.blocks f.building 2) (f.owned :: f.mem.scopes)
  have size : m.blocks.size = f.object.root + 3 := by simp [m,blocks,object]
  exact retireThree (m := m) (scope := f.params)
    (t := .ptr f.schema.ty) (u := .int) (r := f.schema.ptr)
    (x := .ptr f.object.loc) (y := .num f.value) (z := .ptr f.tail) (by rw [size]; rfl)

theorem register (f : Allocation) :
    f.complete.onExit "" (.loc f.object.loc) = f.registered := by
  have present : f.complete.blocks[f.object.root]? = some (some f.building) := by
    simp only [complete,Object.holes,blocks,object,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  simp only [Memory.onExit,Memory.markLive,PairStorage.loc,present,
    show f.complete.scopes = f.owned :: f.mem.scopes from rfl]
  change Memory.mk (f.complete.blocks.setIfInBounds f.object.root (some f.temporary))
    (Memory.schedule f.owned f.object.loc "" :: f.mem.scopes) = _
  simp [complete,registered,Object.holes,blocks,object,Array.setIfInBounds,Array.set_push,Nat.add_assoc]

theorem transfer (nz : f.object.root ≠ 0) :
    f.registered.toHeap (.loc f.object.loc) = .ok (f.allocated.enter,.ptr f.object.loc) := by
  let slot : Memory.ResultSlot :=
    ⟨f.object.loc,f.temporary,Memory.schedule f.owned f.object.loc "",f.mem.scopes,""⟩
  have present : f.registered.blocks[f.object.root]? = some (some f.temporary) := by
    simp only [registered,Object.holes,blocks,object,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  have equal : (f.object.loc == f.object.loc) = true := by
    change (f.object.root == f.object.root && true) = true
    simp
  have ok : Memory.Completed f.registered (.loc f.object.loc) slot := by
    refine ⟨rfl,rfl,present,nz,rfl,rfl,rfl,rfl,rfl,.head _,?_⟩
    simp [slot,Memory.schedule,Memory.exitsAt,equal,owned]
  have detached : slot.detach = {} := by
    simp [slot,Memory.ResultSlot.detach,Memory.schedule,Memory.exitsAt,owned,PairStorage.loc]
    exact equal
  have changeRoot : f.registered.transfer slot (.dynamic false) = f.allocated.enter := by
    unfold Memory.transfer
    rw [detached]
    change Memory.mk (f.registered.blocks.setIfInBounds f.object.root (some f.object.header))
      ({} :: f.mem.scopes) = _
    simp [registered,allocated,Memory.enter,Object.holes,blocks,object,Array.setIfInBounds,
      Array.set_push,Nat.add_assoc]
  simp only [Memory.toHeap,Memory.completed_iff.mpr ok,changeRoot]
  rfl

theorem make {heap ctor : Info} {lhs rhs : Expr} (ty : ctor.ty = f.schema.ty)
    (target : heap.ty = .ptr f.schema.ty)
    (notMain : f.schema.ctor ≠ "main")
    (link : Selected p f.schema) (nz : f.object.root ≠ 0)
    (rt : f.mem.constantFloor = none) (space : f.object.root + 6 ≤ 2^31)
    (x : Eval p lhs f.mem.enter (.num f.value) f.mem.enter)
    (tail : Eval p rhs f.mem.enter (.ptr f.tail) f.mem.enter) :
    Eval p (.newObj heap none (some (.construct ctor f.schema.ctor [lhs,rhs]))) f.mem.enter (.ptr f.object.loc) f.allocated.enter := by
  intro k vs
  refine To.step (u := .live (.eval (.construct ctor f.schema.ctor
      [lhs,rhs]) ::
      .heapObject heap :: k) vs f.mem.enter) ?_ rfl ?_
  · change [State.live (newObjectCode heap (some (.construct ctor f.schema.ctor [lhs,rhs])) ++ k) vs f.mem.enter] = _
    simp [newObjectCode,target,Schema.ty]
  refine (Initializer.two x tail (launch ty link nz rt space k vs)).trans ?_
  refine (init link.valid nz rt (p := p) (f.continuation heap k) vs).trans ?_
  refine To.step (u := .live (.leave :: .barrier :: .drop :: f.afterCtor heap k)
    (.unit :: vs) (f.stage 2)) ?_ rfl ?_
  · change [fallthrough f.schema.ctor .void _ _ _] = _
    simp [fallthrough,notMain]
    rfl
  refine (To.leave ?_).trans ?_
  · have empty : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
    simp [Memory.actions,stage,params,empty]
  rw [retire]
  refine (Segment.one rfl rfl).trans ?_
  refine To.step (u := .live (f.afterCtor heap k) vs f.complete) rfl rfl ?_
  refine (To.register "" (.loc f.object.loc)).trans ?_
  rw [register]
  refine Segment.one ?_ rfl
  change [heapObject heap k (.loc f.object.loc :: vs) f.registered] = _
  simp [heapObject,pop,transfer nz,Bind.bind,Except.bind,Pure.pure,Except.pure,Theseus.checked]

end Allocation
end Theseus.Framework.Pair
