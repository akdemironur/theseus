import Theseus.Library.Ring.CtorFields

/-! Start the empty popper member at its reserved identity. Transfer
its cleanup entry to the enclosing object on successful initialization.
The default argument remains in the caller's full expression. -/
namespace Theseus.Library.Ring.Fresh
open Logic Logic.Indexed

variable (f : Fresh) (n : Nat)

def popScope := {f.paramScope with owned := (f.bs.size+6) :: f.paramScope.owned}
def popExit := {f.popScope with exits := [("",.loc f.site.popper)]}
def popStarted := f.during n 4 (f.popper .constructing false) f.popScope
def popReady := f.during n 4 (f.popper .live false) f.popExit

theorem popAt (k : Nat) (pop : Block) (sc : Scope) :
    (f.during n k pop sc).blocks[f.site.popper.block]? = some (some pop) := by
  simp (disch := omega) only [ite_eq_right,during,building,objects,site,atSlot,
    Array.getElem?_push,Array.size_push]
  rfl

theorem popElement (phase : Phase) (sc : Scope) :
    (f.during n 4 (f.popper phase false) sc).element f.site.popper =
      .ok (f.popper phase false) := by
  simp only [Memory.element,Memory.storageAt,popAt,
    show f.site.popper.block ≠ 0 from Nat.succ_ne_zero _,↓reduceIte]
  rfl

theorem popChange (k : Nat) (pop other : Block) (sc : Scope) :
    (f.during n k pop sc).blocks.setIfInBounds f.site.popper.block (some other) =
      (f.during n k other sc).blocks := by
  simp (disch := omega) [during,building,objects,site,atSlot,
    Array.setIfInBounds,Array.set_push,Nat.add_assoc]

variable {p : Program}

theorem beginPopper :
    (f.stage n 4).beginRecord [] (some (.record popperName)) p.records none
      none false (some f.site.popper) = .ok (f.popStarted n,.loc f.site.popper) := by
  have reserved : (f.stage n 4).element f.site.popper =
      .ok (f.popper .reserved false) := f.popElement n .reserved f.paramScope
  have held : (f.stage n 4).retainedMember? (some f.site.popper) = none := by
    simp [Memory.retainedMember?,stage,popAt,popper]
  have storage : (f.stage n 4).storageAt f.site.popper =
      .ok (f.popper .reserved false) := by
    simp [Memory.storageAt,stage,popAt,show f.site.popper.block ≠ 0 from Nat.succ_ne_zero _]
  rw [Memory.beginRecord,held]
  simp only [Memory.record,show (f.stage n 4).scopes =
    f.paramScope :: f.registered :: f.sc :: f.rest by rfl,reserved,storage,
    Bind.bind,Except.bind,Pure.pure,Except.pure]
  change Except.ok (Memory.mk ((f.stage n 4).blocks.setIfInBounds f.site.popper.block
      (some (f.popper .constructing false))) (f.popStarted n).scopes,Value.loc f.site.popper) = _
  rw [stage,popChange]
  rfl

theorem registerPopper :
    (f.popStarted n).onExit "" (.loc f.site.popper) = f.popReady n := by
  simp only [Memory.onExit,popStarted,Memory.markLive,popAt,
    show (f.during n 4 (f.popper .constructing false) f.popScope).scopes =
      f.popScope :: f.registered :: f.sc :: f.rest by rfl]
  change Memory.mk ((f.during n 4 (f.popper .constructing false) f.popScope).blocks.setIfInBounds
      f.site.popper.block (some (f.popper .live false)))
      (Memory.schedule f.popScope f.site.popper "" :: f.registered :: f.sc :: f.rest) = _
  rw [popChange]
  have schedule : Memory.schedule f.popScope f.site.popper "" = f.popExit := by
    simp [Memory.schedule,popScope,popExit,paramScope,site,atSlot]
  rw [schedule]
  rfl

theorem detachPopper :
    Memory.detach f.site.popper (f.popReady n).scopes =
      .ok ("",f.paramScope :: f.registered :: f.sc :: f.rest) := by
  simp [Memory.detach,popReady,during,popExit,popScope,site,atSlot,Tag.locEq,bne,
    Pure.pure,Except.pure]
  rfl

variable {f n}

theorem adoptPopper (r : Range f.before f.base n) :
    (f.popReady n).initField (.loc f.site.loc) Source.popperField (.loc f.site.popper) =
      .ok (f.stage n 5) := by
  have re : (f.popReady n).element f.site.loc =
      .ok (f.header .constructing) := root r 4 _ _
  have be : (f.popReady n).element f.site.popper =
      .ok (f.popper .live false) := f.popElement n .live f.popExit
  have position : (f.popReady n).rootPosition (f.popReady n).blocks.size f.site.loc.block =
      some (f.bs.size,0) := by
    have atRoot : (f.popReady n).blocks[f.site.loc.block]? =
        some (some (f.header .constructing)) := by
      simp (disch := omega) only [ite_eq_right,popReady,during,building,objects,site,atSlot,
        Nat.add_zero,Array.getElem?_push,Array.size_push]
      rfl
    rw [show (f.popReady n).blocks.size = f.bs.size+10 by
      simp [popReady,during,building,objects],Memory.rootPosition]
    simp only [atRoot]; rfl
  have binding : (f.header .constructing).fields.find? (·.id == Source.popperField.id) =
      some ⟨popperId,false,some f.site.popper,0⟩ := by rfl
  have empty : Memory.isBaseSlot Source.popperField = false := by decide +kernel
  have eq : (some f.site.popper == some f.site.popper) = true := by
    change (f.site.popper == f.site.popper) = true
    simp [Tag.addrEq]
  have sep : (f.site.popper.block == f.bs.size) = false := by simp [site,atSlot]
  have same : ((f.popper .live false).position == some (f.site.loc.block,0)) = true := by
    change (f.bs.size == f.bs.size && true) = true
    simp
  simp only [Memory.initField,Memory.adopt,re,be,position,Bind.bind,Except.bind,Pure.pure,
    Except.pure,binding,empty,detachPopper,eq,sep,same,bne]
  change Except.ok (Memory.mk ((f.popReady n).blocks.setIfInBounds f.site.popper.block
    (some (f.popper .live true))) (f.stage n 5).scopes) = _
  rw [popReady,popChange]
  rfl

end Theseus.Library.Ring.Fresh
