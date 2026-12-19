import Theseus.Library.Ring.CtorBody

/-! Retire the pointer parameters and receiver. Transfer the completed
named result and its destructor to the caller scope while leaving the
default argument on the initializer's cleanup list. -/
namespace Theseus.Library

theorem Method.releaseThree (bs : Array (Option Block)) (sc : Scope) (rest : List Scope)
    (a b c : Ty) (x y z : Value)
    (owned : sc.owned = [bs.size+2,bs.size+1,bs.size]) :
    (Memory.mk (((bs.push (some (param a x))).push (some (param b y))).push
        (some (param c z))) (sc :: rest)).leave =
      ⟨((bs.push none).push none).push none,rest⟩ := by
  let start := Memory.mk (((bs.push (some (param a x))).push
    (some (param b y))).push (some (param c z))) rest
  let step := fun (m : Memory) (id : Nat) => {m with blocks := m.blocks.setIfInBounds id none}
  let second := step start (bs.size+2)
  let third := step second (bs.size+1)
  have last : start.blocks[bs.size+2]? = some (some (param c z)) := by
    simp only [start,Array.getElem?_push,Array.size_push]
    rfl
  have mid : second.blocks[bs.size+1]? = some (some (param b y)) := by
    simp (disch := omega) [second,step,Array.getElem?_setIfInBounds_ne,
      start,Array.getElem?_push]
  have first : third.blocks[bs.size]? = some (some (param a x)) := by
    simp (disch := omega) [third,second,step,Array.getElem?_setIfInBounds_ne,
      start,Array.getElem?_push]
    omega
  simp only [Memory.leave,owned,List.foldl_cons,List.foldl_nil]
  change Method.release (Method.release (Method.release start (bs.size+2)) (bs.size+1)) bs.size = _
  rw [Method.release_param last]
  change Method.release (Method.release second (bs.size+1)) bs.size = _
  rw [Method.release_param mid]
  change Method.release third bs.size = _
  rw [Method.release_param first]
  simp (disch := omega) [third,second,step,start,Array.setIfInBounds,Array.set_push,Nat.add_assoc]

namespace Ring.Fresh
open Logic Logic.Indexed
variable (f : Fresh) (n : Nat)

theorem retire_params : (f.stage n 5).leave = f.completed n := by
  apply Method.releaseThree (f.building n 5 (f.popper .live true)) f.paramScope
    (f.registered :: f.sc :: f.rest) (.ptr (.record ringName)) (.ptr .int) (.ptr .int)
    (.ptr f.site.loc) (.ptr f.base) (.ptr (advance f.base n))
  simp [paramScope,building,objects]

def published : Scope :=
  {f.named with
    owned := [f.bs.size,f.bs.size+1]
    exits := [("",.loc f.site.loc),("",.loc (f.atSlot 1))]}

def outer : Scope := {f.scheduled with names := f.sc.names}
def inner : Scope := {f.registered with owned := [f.bs.size+1]}

def current (s : Scope) (sc : Scope) : Memory :=
  ⟨f.allocated n .live (some (temporary .live)),s :: sc :: f.rest⟩

theorem rootAt (phase : Phase) (tmp : Option Block) :
    (f.allocated n phase tmp)[f.bs.size]? = some (some (f.header phase)) := by
  simp (disch := omega) only [ite_eq_right,allocated,objects,Array.getElem?_push,Array.size_push]
  rfl

theorem tempAt (tmp : Option Block) :
    (f.allocated n .live tmp)[f.bs.size+1]? = some tmp := by
  simp (disch := omega) only [ite_eq_right,allocated,objects,Array.getElem?_push,Array.size_push]
  rfl

theorem publish :
    (f.completed n).onExit "" (.loc f.site.loc) = f.current n f.published f.sc := by
  have schedule : Memory.schedule f.registered f.site.loc "" = f.published := by
    simp [Memory.schedule,registered,published,pending,site,atSlot,Tag.locEq,bne]
  simp only [Memory.onExit,completed,Memory.markLive,show f.site.loc.block = f.bs.size by rfl,
    rootAt,schedule]
  change Memory.mk ((f.allocated n .constructing (some (temporary .live))).setIfInBounds
    f.bs.size (some (f.header .live))) (f.published :: f.sc :: f.rest) = _
  simp [current,allocated,objects,Array.setIfInBounds,Array.set_push,Nat.add_assoc]

variable {f n}

theorem current_element (r : Range f.before f.base n) (s sc : Scope) :
    (f.current n s sc).element f.site.loc = .ok (f.header .live) := by
  simp only [Memory.element,Memory.storageAt,current,show f.site.loc.block = f.bs.size by rfl,
    rootAt,nz r,↓reduceIte]
  rfl

theorem promote (r : Range f.before f.base n) :
    (f.current n f.published f.sc).promote (.loc f.site.loc) =
      .ok (f.current n f.inner f.outer) := by
  let m := f.current n f.published f.sc
  have position : m.rootPosition m.blocks.size f.site.loc.block = some (f.bs.size,0) := by
    rw [show m.blocks.size = f.bs.size+10 by simp [m,current,allocated,objects],Memory.rootPosition]
    simp only [m,current,show f.site.loc.block = f.bs.size by rfl,rootAt]; rfl
  have move : Memory.extensionTarget m (.loc f.site.loc) =
      .ok (f.bs.size,f.published,f.sc,f.rest) := by
    simp only [Memory.extensionTarget,show m.element f.site.loc = .ok (f.header .live) from current_element r _ _,position,
      show m.scopes = f.published :: f.sc :: f.rest by rfl,Bind.bind,Except.bind,Pure.pure,Except.pure]
    simp [published]
  change m.promote (.loc f.site.loc) = _
  simp only [Memory.promote,move,Bind.bind,Except.bind,Pure.pure,Except.pure]
  simp [Memory.moveSelected,published,Memory.selectedCleanup,site,atSlot,
    Memory.movesWith,named]
  rfl

end Ring.Fresh
end Theseus.Library
