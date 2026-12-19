import Theseus.Library.Ring.CtorPopper

/-! Constructor body through the custom assertion node. The popper
initializer uses the actual move expression and empty implicit
memberwise constructor. Its adoption is the sole lifetime event. -/
namespace Theseus.Library.Ring.Fresh
open Logic Logic.Indexed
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
