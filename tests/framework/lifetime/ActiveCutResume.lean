import ActiveCut

namespace Composition.ActiveCut
open Theseus Logic Framework Framework.Failure Framework.LifetimeComposition
open RollbackTrace Library.Recovery
open scoped CoreLife.Validator

def finishCode : Code :=
  .endCall dtor.key .void :: .drop :: .destroyMembers (.loc inner.addr) :: waitingCode

def inside : Port := ⟨.exec dtor.fn.body :: finishCode,q.vs,.fall,running⟩
def assigned : Port := ⟨finishCode,q.vs,.fall,effect⟩
def keep : Outside := ⟨fun j => cell.block ≠ j,running.scopes⟩

open Iris Iris.BI
local bi (IProp CppGF)

/-- The borrowed integer is the only write support of the active body.
    The other blocks and the entire scope stack are retained, and an
    arbitrary caller assertion passes through the same action. -/
theorem writeFrame (γ : GName) (F : Assertion) :
    Fragment γ body keep inside assigned iprop(point γ cell slot.generation 5 ∗ F)
      iprop(point γ cell slot.generation 8 ∗ F) [] := by
  have valid : HasInt running cell slot 5 := by cpp_live_int
  apply Fragment.frame
  apply Fragment.lift (writeInner finishCode q.vs)
  · refine ⟨List.suffix_refl _,List.suffix_refl _,?_⟩
    intro j ne
    exact Array.getElem?_setIfInBounds_ne ne
  · exact write_point valid 8

/-- Record the actual scan and the retirement instruction separately.
    No child of Inner owns storage through the reference field. -/
def scan : State :=
  .live (.destroyMembers (.loc inner.addr) :: waitingCode) q.vs effect.leave
def ending : State := .live (.endObject (.loc inner.addr) :: waitingCode) q.vs effect.leave
def ready : State := .live waitingCode q.vs afterInner

theorem returned : To body assigned.state scan := by
  refine To.step (u := .live (.leave :: .drop :: .destroyMembers (.loc inner.addr) ::
    waitingCode) (.unit :: q.vs) effect) (by lifetime_eq) rfl ?_
  exact (To.leave (by lifetime_eq)).trans (Segment.one rfl rfl)

theorem scanned : To body scan ending ∧ effect.leave.memberActions (.loc inner.addr) = [] :=
  ⟨Segment.one (by lifetime_eq) rfl,by lifetime_eq⟩

theorem finished : To body ending ready := Segment.one rfl rfl

def nextBlock := afterInner.blocks[outer.addr.block]?.join.get (by lifetime_eq)
def restoring := destroying afterInner outer.addr nextBlock
def nextSlot := restoring.enter.blocks[cell.block]?.join.get (by lifetime_eq)
def afterOuter := (putInt restoring.enter cell nextSlot 31).leave.leave.finishDestruction
  (.loc outer.addr)

def nextDtor := Framework.checked (Framework.definition body outer.dtor) rfl

theorem writeOuter : Exec body nextDtor.fn.body restoring
    (putInt restoring.enter cell nextSlot 31).leave := by
  cpp_member_body

theorem sibling : Leaf body outer afterInner afterOuter := by
  refine Leaf.explicit (m := afterInner) (a := outer.addr) (g := outer.generation)
    (b := nextBlock) nextDtor ?_ ?_ (by decide) ?_ ?_ ?_ rfl (by decide)
    ?_ writeOuter ?_ ?_ ?_
  all_goals intros; lifetime_eq

def last : State := .live (rest q.ex q.k) q.vs afterOuter
def released := afterOuter.finishDestruction (.loc parent)
def resume : State := .live (.propagate q.ex :: q.k) q.vs released

theorem release : To body last resume := Segment.one rfl rfl

theorem suffix : Segment body assigned.state resume [.entered outer] :=
  returned.trans (scanned.1.trans (finished.trans
    ((sibling.dispose (rest q.ex q.k) q.vs).trans release)))

theorem active :
    Segment body (initial body) assigned.state [.adopted outer,.adopted inner,.entered inner] :=
  queued.trans (entered.trans (writeInner finishCode q.vs))

theorem complete : Segment body (initial body) resume (Failure.word [inner,outer]) :=
  active.trans suffix

end Composition.ActiveCut
