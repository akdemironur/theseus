import Theseus.Library.Mini.TrackedHeap
import Theseus.Library.TwoFields

/-! The copy hook may throw after both scalar initializers have run.
Member cleanup is required, but a destructor for the incomplete tracked
object must never run. The exception survives until the caller catches it. -/
namespace Theseus.Library.Mini.Tracked.Build
open Logic Logic.Indexed Theseus.Library.Dynamic Dynamic.Rollback

variable {p : Program} {f : Build} {i : Info} {src : Item} {e : Expr}
  {k rest : Code} {vs : Stack} {s t : String} {b : Budget}

def ex (f : Build) := Catch.object (f.m.blocks.size+5)
def aborted (f : Build) := install f.complete (errorBlock 72)
def freed (f : Build) := TwoFields.erase f.aborted f.x.root
def failed (f : Build) := install (Method.padded f.m 5) (errorBlock 72)

theorem leave_copy (f : Build) (src : Item) :
    (install (Method.padded (f.frame (.ref "d7" src) 2) 1) (errorBlock 72)).leave =
      f.aborted := by
  let m := f.stage 2
  let tmp := install (Method.padded (install m (Method.self trackedCls f.x.loc)) 1) (errorBlock 72)
  have pres : tmp.blocks[m.blocks.size]? = some (some (Method.self trackedCls f.x.loc)) := by
    simp [tmp,Method.padded,Object.holes,install,Array.getElem?_push,-size]
    intro eq; omega
  change Method.release tmp m.blocks.size = install (Method.padded m 2) (errorBlock 72)
  rw [Method.release_param (t := .ptr trackedTy) (v := .ptr f.x.loc) pres]
  simp (disch := omega) [tmp,install,Method.padded,Object.holes,Array.setIfInBounds,Array.set_push,-size]
  repeat' first | rfl | omega | split

theorem unwind :
    To p (.live (.propagate f.ex :: f.tail i k) vs
          (install (Method.padded (f.inside src) 1) (errorBlock 72)))
      (.live (.destroyMembers (.loc f.x.loc) :: .propagate f.ex :: .heapObject i :: k)
        vs f.aborted) := by
  refine (Arguments.propagate (rest := f.endCopy i k) rfl rfl).trans ?_
  refine (Arguments.propagate (rest := .drop :: f.publish i k) rfl ?_).trans ?_
  · have empty : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
    change (install (Method.padded (f.frame (.ref "d7" src) 2) 1) (errorBlock 72)).actions = []
    simp [Memory.actions,install,Method.padded,frame,Method.frame,Method.scope,empty]
  change To p (.live _ vs
    (install (Method.padded (f.frame (.ref "d7" src) 2) 1) (errorBlock 72)).leave) _
  rw [leave_copy]
  exact Segment.one rfl rfl

theorem abandon :
    To p (.live (.destroyMembers (.loc f.x.loc) :: k) vs f.aborted)
      (.live k vs f.freed) := by
  have shape : TwoFields.Shape f.building f.x.root "d5" "d6" 0 8 :=
    ⟨by simp [building,temporary],rfl,rfl,rfl,rfl⟩
  refine TwoFields.teardown (t := .int) (u := planPtr) (v := .num f.value) (w := .ptr f.q.loc)
    shape ?_ ?_ ?_ rfl rfl
  all_goals
    simp only [aborted,install,complete,Method.padded,Object.holes,stage,blocks,x,
      Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split

theorem retired (f : Build) :
    f.freed = {f.failed with scopes := f.owned :: f.m.scopes} := by
  simp (disch := omega) [freed,TwoFields.erase,aborted,failed,install,complete,Method.padded,
    stage,blocks,x,Object.holes,Array.setIfInBounds,Array.set_push,Nat.add_assoc]

theorem leave_failed (f : Build) : f.freed.leave = f.failed := by
  rw [retired]
  have dead : f.failed.blocks[f.x.root]? = some none := by
    simp only [failed,install,Method.padded,Object.holes,x,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  change Method.release f.failed f.x.root = _
  have sz : f.failed.blocks.size = f.m.blocks.size+6 := by
    simp [failed,install,Method.padded,Object.holes]
  simp only [Method.release,dead,Memory.expire,sz]
  rw [Memory.retire,dead]

theorem new_failed (link : Header.Linked library p) (plan : PlanAt f.m f.q b)
    (h : Members f.m f.q src) (v : f.value = src.value)
    (zero : b.copies = 0) (room : f.m.blocks.size + 6 ≤ 2^31)
    (read : Eval p e f.m.enter (.loc src.loc) f.m.enter) (ordinary : Object.Ordinary k)
    (safe : escapesCleanup f.ex k = false) :
    To p (.live (.eval (.newObj (⟨ptrTy,.prvalue,s⟩ : Info) none
          (some (.construct (⟨trackedTy,.prvalue,t⟩ : Info) trackedCopyName [e]))) :: k) vs f.m.enter)
      (.live (.propagate f.ex :: .heapObject (⟨ptrTy,.prvalue,s⟩ : Info) :: k) vs f.freed) := by
  have room4 : f.x.root + 4 ≤ 2^31 := by change f.m.blocks.size + 4 ≤ 2^31; omega
  refine (check link plan h v room4 read).trans ?_
  have size : (f.inside src).blocks.size+1 = f.m.blocks.size+5 := by rw [inside_size]
  have raise := Charge.exception .copy (i := Source.info "27:5" .void) (order := [0])
    (stack := .ptr f.q.loc :: vs) (vs := vs) (k := f.tail (⟨ptrTy,.prvalue,s⟩ : Info) k) link
    (inside_plan (src := src) plan) zero rfl (dispatch plan ordinary)
    (by rw [inside_size]; exact room) (by rw [size]; exact safe)
  rw [size] at raise
  exact raise.trans (unwind.trans abandon)

theorem failed_scope (link : Header.Linked library p) (plan : PlanAt f.m f.q b)
    (h : Members f.m f.q src) (v : f.value = src.value)
    (zero : b.copies = 0) (room : f.m.blocks.size + 6 ≤ 2^31)
    (read : Eval p e f.m.enter (.loc src.loc) f.m.enter) (ordinary : Object.Ordinary k)
    (safe : escapesCleanup f.ex k = false) (next : nextUnwind f.ex k = .cleanup [.leave] rest) :
    To p (.live (.eval (.newObj (⟨ptrTy,.prvalue,s⟩ : Info) none
          (some (.construct (⟨trackedTy,.prvalue,t⟩ : Info) trackedCopyName [e]))) :: k) vs f.m.enter)
      (.live (.propagate f.ex :: rest) vs f.failed) := by
  refine (new_failed link plan h v zero room read ordinary safe).trans ?_
  rw [← leave_failed]
  apply Arguments.propagate (by exact next)
  have empty : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
  simp [retired,Memory.actions,owned,empty]

end Theseus.Library.Mini.Tracked.Build
