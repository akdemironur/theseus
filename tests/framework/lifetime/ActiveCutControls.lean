import ActiveCutEnd

namespace Composition.ActiveCut
open Theseus Logic Framework Framework.Failure Framework.LifetimeComposition
open RollbackTrace Library.Recovery
open scoped CoreLife.Validator

/-- The mutated instruction pushes the same request in front of the
    actual continuation. The unrestricted relation faults immediately.
    The scalar delete path rejects the active receiver for the same reason. -/
def Refused (i : Port) : Prop :=
  let bad := State.live (inner.instr :: i.code) i.stack i.mem
  let reason := Fault.ub "destructor already running"
  CoreLife.outgoing body bad = [.final (.fault reason)] ∧
  i.mem.free false (.ptr inner.addr) = .error reason ∧
  i.mem.blocks[inner.addr.block]? = some (some {receiver with phase := .destroying})

theorem atEntry : Refused inside := by
  refine ⟨?_,?_,?_⟩ <;> lifetime_eq

theorem afterWrite : Refused assigned := by
  refine ⟨?_,?_,retained.2.2.2.1⟩ <;> lifetime_eq

theorem pending :
    receiver.generation = inner.generation ∧ receiver.storage = .member ∧
    outer.Eligible effect ∧ ¬ inner.Eligible effect ∧
    effect.leave.blocks[inner.addr.block]? = some (some {receiver with phase := .destroying}) ∧
    effect.leave.blocks[outer.addr.block]? = effect.blocks[outer.addr.block]? := by
  refine ⟨?_,?_,⟨nextBlock,?_,?_,?_,?_,?_,rfl,by decide⟩,?_,?_,?_⟩
  all_goals try lifetime_eq
  rintro ⟨_,present,_,live,_⟩
  rw [retained.2.2.2.1] at present
  cases present
  contradiction

theorem between :
    Ended afterInner inner ∧ outer.Eligible afterInner ∧
    afterInner.address (.loc inner.addr) = .ok (.ptr inner.addr) ∧
    afterInner.member (.loc inner.addr) "d3" = .error (.ub "object outside its lifetime") ∧
    afterInner.beginDestruction (.loc inner.addr) =
      .error (.ub "destruction outside its lifetime") ∧
    afterInner.load (.loc cell) = .ok (.num 8) := by
  have h := Memory.finish_member_spec pending.2.2.2.2.1 pending.2.1 (by decide) .uninit
  have off := Memory.ended_inaccessible h.2.1 rfl (by decide) rfl
    (Nat.pos_of_ne_zero (by exact of_decide_eq_true (by lifetime_eq))) "d3"
  exact ⟨⟨_,h.2.1,pending.2.1,rfl,pending.1,rfl⟩,sibling.eligible,
    by lifetime_eq,off.1,off.2,by lifetime_eq⟩

/-- Both generations remain allocated and ended. The parent is still
    unpublished, and only its release removes the three storage blocks. -/
theorem withheld :
    Ended afterOuter inner ∧ Ended afterOuter outer ∧
    (∃ b, afterOuter.blocks[parent.block]? = some (some b) ∧
      b.phase = .constructing ∧ b.destructor = none) ∧
    afterOuter.load (.loc cell) = .ok (.num 31) ∧
    afterOuter.load q.ex.loc = .ok (.num 7) := by
  obtain ⟨b,here,props⟩ := between.1
  have same : afterOuter.blocks[inner.addr.block]? = afterInner.blocks[inner.addr.block]? :=
    by lifetime_eq
  let source := afterOuter.blocks[parent.block]?.join.get (by lifetime_eq)
  refine ⟨⟨b,same.trans here,props⟩,sibling.ended,⟨source,?_,?_,?_⟩,?_,?_⟩ <;> (try dsimp only [source]) <;> lifetime_eq

theorem reclaimed :
    released.blocks[inner.addr.block]? = some none ∧
    released.blocks[outer.addr.block]? = some none ∧
    released.blocks[parent.block]? = some none ∧
    released.load (.loc cell) = .ok (.num 31) ∧ released.load q.ex.loc = .ok (.num 7) := by
  repeat' first | apply And.intro | lifetime_eq

theorem wrongHistory :
    ¬ Segment body assigned.state (.final (.normal 24)) [.entered inner,.entered outer] := by
  intro bad
  exact noSecond (LifetimeComposition.progress bad) (.head _)

theorem earlyRelease : ¬ Released afterOuter [inner,outer] [] [] := by
  intro gone
  obtain ⟨b,here,_⟩ := withheld.1
  have absent := gone inner.addr (.head _)
  rw [here] at absent
  cases absent

/-- Counterfactual instruction immediately before Inner returns. The
    suspended exception is still below both member actions. A fresh
    throw here reaches it before any handler or nonthrowing boundary. -/
theorem escaping (i : Info) :
    To body (.live (.throwValue i .int :: finishCode) (.num 9 :: q.vs) effect)
      (.final (.terminated "exception escaped cleanup during unwinding")) :=
  Segment.one (by lifetime_eq) rfl

end Composition.ActiveCut
