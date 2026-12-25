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

/-! Constructor body through the custom assertion node. The popper
initializer uses the actual move expression and empty implicit
memberwise constructor. Its adoption is the sole lifetime event. -/
variable {p : Program} {f : Fresh} {n : Nat} {k : Code} {vs : Stack}

def popInfo := Source.info "515:7" (.record popperName)
def popTail (k : Code) := Instr.initField popInfo none Source.popperField :: k

theorem launchPopper (link : Header.Linked library p) (r : Range f.before f.base n) :
    launchCtor p popInfo "" [0] (popTail k) (.loc (f.atSlot 1) :: vs) (f.stage n 4) false =
      .live (.register "" (.loc f.site.popper) :: popTail k) vs (f.popStarted n) := by
  have owner : fieldOwner (f.stage n 4) none = .ok (.loc f.site.loc) := receiver_ok r 4 _ _ rfl
  have elem : (f.stage n 4).element f.site.loc = .ok (f.header .constructing) := root r 4 _ _
  have zero : inheritedZero (f.stage n 4) (popTail k) = .ok false := by
    simp only [inheritedZero,popTail,owner,Memory.preZeroed,Source.popperField,elem,
      Bind.bind,Except.bind,Pure.pure,Except.pure]
    rfl
  have dest : recordDestination (f.stage n 4) (popTail k) = .ok (some f.site.popper) := by
    simp only [recordDestination,popTail,owner,Source.popperField,Memory.member,Memory.recordAt,
      elem,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rfl
  simp only [launchCtor,show replacementSite (popTail k) = none by rfl,constructObject,
    show popInfo.ty = .record popperName by rfl,Source.popper_def link,
    show directResult? (popTail k) = none by rfl,
    show constructionSite (popTail k) = popTail k by rfl,
    zero,dest,show arrayDestination (popTail k) = none by rfl,
    show baseDestination (popTail k) = none by rfl,Source.popperRecord,
    Bind.bind,Except.bind,Bool.false_or,beginPopper]
  rfl

theorem initPopper (link : Header.Linked library p) (r : Range f.before f.base n) :
    Segment p (.live (.exec (.fieldInit Source.popperField Source.initPopper) :: k) vs (f.stage n 4))
      (.live k vs (f.stage n 5)) f.events := by
  have move : Eval p Source.movePopper (f.stage n 4) (.loc (f.atSlot 1)) (f.stage n 4) :=
    Eval.cast (Eval.var rfl) (by decide) rfl
  refine Segment.lead (u := .live (.evalField none Source.popperField Source.initPopper :: k)
    vs (f.stage n 4)) rfl rfl ?_
  refine Segment.lead (u := .live (.eval Source.initPopper :: popTail k) vs (f.stage n 4))
    rfl rfl ?_
  refine (EvalWord.constructOne (w := []) move (launchPopper link r)).trans ?_
  refine (To.register _ _).trans ?_
  rw [registerPopper]
  refine Segment.one ?_ ?_
  · change [initializeField popInfo none Source.popperField k (.loc f.site.popper :: vs)
      (f.popReady n)] = _
    have owner : fieldOwner (f.popReady n) none = .ok (.loc f.site.loc) := receiver_ok r 4 _ _ rfl
    simp [initializeField,pop,checked,owner,adoptPopper r,Bind.bind,Except.bind,
      Pure.pure,Except.pure]
  · simp only [RollbackTrace.observe,popTail,Source.popperField,stage,popAt]
    rfl

theorem init_body (link : Header.Linked library p) (r : Range f.before f.base n)
    (direct : Range.direct f.before f.base) (pos : 0 < n) (bound : n ≤ 2^32) :
    Segment p (.live (.exec Source.ctorBody :: k) vs (f.stage n 0))
      (.live k vs (f.stage n 5)) f.events := by
  refine Arguments.seq.trans ?_
  refine (data r direct pos _ _).trans ?_
  refine (used r _ _).trans ?_
  refine (limit r bound _ _).trans ?_
  refine (front r _ _).trans ?_
  refine (initPopper link r).follow ?_
  exact Arguments.block.trans ((Source.assert_power _ _).trans (To.leave rfl))

end Theseus.Library.Ring.Fresh
