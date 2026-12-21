import tests.framework.partial.Check
import Theseus.Framework.LifetimeGrowth
import Theseus.Logic.Transfer

/-! Independent finalization at the paid, false guard of drain_until.
    At this cut each consumed node is already deleted by the loop. The
    activation still owns the synthetic receiver. The caller retains its
    own scopes, pending actions, reference and unrelated permissions. -/
noncomputable section
namespace Theseus.Tests.Interaction
open Framework Framework.VC Logic Logic.Indexed Library Library.IntList
open JointPartial
open JointDrain (Mark first)
open Iris Iris.BI
local bi (IProp CppGF)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {γ : GName} {m : Memory} {s : Site} {a : Addr} {xs : List Node} {key : Int}
  {k code : Code} {vs args : Stack} {z : Mark m}

def Closure (γ : GName) (m : Memory) (s : Site) (xs : List Node) (key : Int)
    (code k : Code) (args vs : Stack) (out : Memory) : Prop :=
  Result m out s xs key ∧
  To program (.live code args m) (.live k (.unit :: vs) out) ∧
  iprop(heap γ m ∗ representation γ s xs ⊢ |==>
    (heap γ out ∗ representation γ s (suffix key xs)))

/-- The same actual memory is required by the loop, cleanup, execution
    segment and indexed update. There is no numeric-only retirement. -/
def Closing :=
  ∀ {γ m s xs a key} {z : Mark m} {code k : Code} {args vs : Stack},
    let D := model γ m s xs a key
    D.Live (first m xs) → D.Finished γ site (first m xs) z (D.answer (first m xs)) →
    (D.tested z).blocks.size = (D.store (first m xs)).blocks.size + D.slots (first m xs) →
    To program (.live code args m) (.live (tail k) vs (D.tested z)) →
    Closure γ m s xs key code k args vs (D.returned z)

namespace Hand

/-- Work directly from the consumed prefix, retained suffix and last
    guard. In particular the spent activation needs a separate argument
    from the tombstones of the old nodes. -/
theorem finish : Closing := by
  intro γ m s xs a key z code k args vs D init endAt paid path
  have history := endAt.history
  have finalReady : Ready z.state.val s z.rest := endAt.stop.seen.owns.1
  have no : (D.turn z).flag = false := endAt.stop.seen.checked.1
  have last : z.rest = suffix key xs := by
    refine Eq.trans ?_ (show suffix key z.rest = suffix key xs from endAt.result)
    rw [flag] at no
    cases rem : z.rest with
    | nil => rfl
    | cons n ys =>
      rw [rem] at no
      have hit : key = n.value := by simpa [keepGoing] using no
      simp [suffix,hit]
  have ready : Ready (D.returned z) s z.rest :=
    finalReady.transport (fun _ mem => Object.holes_at (finalReady.layout.owned mem) _)
      finalReady.runtime
  have old : (D.publicStore z).blocks.size = m.blocks.size := z.state.property
  have retired := Changes.holes (D.publicStore z) (D.finalCount z) (footprint s xs)
  have count : (D.returned z).blocks.size = (D.tested z).blocks.size := by
    rw [JointLoop.Model.returned,Method.padded_size,old,JointLoop.Model.tested,
      Method.padded_size,D.storeSize,JointLoop.Model.finalCount]
    change m.blocks.size + (1 + (z.paid + _)) = m.blocks.size + 1 + z.paid + _
    omega
  have exactSlots : (D.returned z).blocks.size = m.blocks.size + (2*(consumed key xs).length+2) := by
    rw [count,paid,D.storeSize,JointLoop.Model.slots,cost]
    change m.blocks.size + 1 + 0 + (2*(consumed key xs).length+1) = _
    omega
  refine ⟨⟨last ▸ ready,history.scopes,exactSlots,by rw [count,paid]; exact init.room,?_,
    fun j was => retired.dead j (history.dead j was),?_,?_,?_⟩,path.trans (leave z),?_⟩
  · intro j lo hi
    exact retired.retired j (by rw [old]; exact lo) hi
  · intro j lt away
    exact (Object.holes_at (by rw [old]; exact lt : j < (D.publicStore z).blocks.size)
      (D.finalCount z)).trans (history.outside j away)
  · obtain ⟨gone,split,dead⟩ := history.split
    change xs = gone ++ z.rest at split
    rw [last] at split
    have eq : gone = consumed key xs := List.append_cancel_right (split.symm.trans (partition key xs))
    rintro j ⟨n,mem,own⟩
    exact retired.dead _ (dead n (eq ▸ mem) j own)
  · rintro j ⟨n,mem,own⟩
    have keep : n ∈ z.rest := last ▸ mem
    have lt := finalReady.layout.owned (show footprint s z.rest j from .inr ⟨n,keep,own⟩)
    exact (Object.holes_at lt (D.finalCount z)).trans (history.kept n keep j own)
  · rw [← last]
    have update : heap γ m ∗ representation γ s xs ⊢ |==>
        (heap γ z.state.val ∗ representation γ s z.rest) := history.update
    have restore : heap γ z.state.val ∗ representation γ s z.rest ⊢
        heap γ (D.returned z) ∗ representation γ s z.rest := endAt.stop.frame
    iintro H
    imod update $$ H with H
    imodintro
    iapply restore $$ H

end Hand

namespace Composed
open LifetimeComposition LifetimeGrowth

/-- Issue both possible keys of the synthetic receiver block at the
    live cut. Padding by nested calls and retired pointer locals never
    issues an additional key. -/
def parameter (m : Memory) (s : Site) : Batch :=
  [(ownerKey m.blocks.size,.owner .auto (.ptr (.record cls)) 1),
   (cellKey ⟨m.blocks.size,0⟩,.cell 0 (.ptr (.record cls)) .live (.ptr s.loc))]

variable {j : Nat}

theorem selfSlot (ready : Ready m s xs) :
    Slot (active m s a j) ⟨m.blocks.size,0⟩ (Method.self cls s.loc)
      0 (.ptr (.record cls)) .live (.ptr s.loc) := by
  have bound := (Array.getElem?_eq_some_iff.mp ready.header).choose
  apply Method.slot_pad (m := Method.body cls s.loc (.ref keyId a) m) (count := j)
  exact ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt bound),
    by simp [Method.body,Method.frame,Memory.enter,Method.Arg.attach],
    Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,Method.runtime ready.runtime⟩

theorem issue (ready : Ready m s xs) :
    heap γ m ⊢ |==> (heap γ (active m s a j) ∗ tickets γ (parameter m s)) := by
  have field := selfSlot (a := a) (j := j) ready
  refine Batch.issue (by simp [parameter,ownerKey,cellKey]) ?_ ?_ ?_
  · intro k e mem
    simp only [parameter,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .allocation ⟨field.nz,field.present,rfl,rfl,rfl⟩
    · exact .element field
  · intro k e valid mem
    obtain ⟨_,present⟩ := valid.present
    have lt := (Array.getElem?_eq_some_iff.mp present).choose
    simp only [parameter,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> exact Nat.lt_irrefl _ lt
  · intro k e valid
    obtain ⟨_,present⟩ := valid.present
    exact valid.transport ((env (a := a) ready j).prior _
      (Array.getElem?_eq_some_iff.mp present).choose) field.runtime

theorem collect (ready : Ready m s xs) :
    heap γ (active m s a j) ∗ tickets γ (parameter m s) ⊢ |==> heap γ (Method.padded m (j+1)) := by
  have field := selfSlot (a := a) (j := j) ready
  apply Batch.retire
  intro k e valid other
  obtain ⟨_,present⟩ := valid.present
  have old : k.1 < m.blocks.size := by
    apply Classical.byContradiction
    intro bad
    by_cases eq : k.1 = m.blocks.size
    · apply other
      simp only [parameter,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false]
      exact valid.single eq field.present rfl
    let frame := Method.body cls s.loc (.ref keyId a) m
    have size : frame.blocks.size = m.blocks.size + 1 := by
      change (Method.frame cls s.loc (.ref keyId a) m).blocks.size = _
      rw [Method.frame_size]; rfl
    have hole := (Changes.holes frame j (fun _ => False)).retired k.1 (by omega)
      (Array.getElem?_eq_some_iff.mp present).choose
    cases hole.symm.trans present
  exact valid.transport ((Object.holes_at old (j+1)).trans
    ((env (a := a) ready j).prior _ old).symm) ready.runtime

/-- The actual tail pops the body scope, produces unit, retires the
    receiver slot and crosses the nonthrowing barrier. -/
theorem release {o : Outside} (ready : Ready m s xs)
    (scopes : m.scopes = o.scopes) (bound : ∀ r, o.protects r → r < m.blocks.size) :
    IndexedCut γ program o ⟨tail k,vs,.fall,active m s a j⟩
      ⟨k,vs,.value .unit,Method.padded m (j+1)⟩ (tickets γ (parameter m s)) emp [] := by
  refine ⟨?_,⟨?_,?_,?_⟩,?_⟩
  · change To program (.live (tail k) vs (active m s a j)) (.live k (.unit :: vs) (Method.padded m (j+1)))
    refine (Arguments.leave rfl).trans ?_
    refine To.step (u := .live (.leave :: .barrier :: k) (.unit :: vs)
      (Method.padded (Method.frame cls s.loc (.ref keyId a) m) j)) ?_ rfl ?_
    · change [fallthrough drainDecl.key .void _ _ _] = _
      simp [fallthrough,show drainDecl.key ≠ "main" by decide]
      rfl
    exact (Method.leave_padded rfl j).trans (Segment.one rfl rfl)
  · rw [← scopes]
    exact ⟨[{}, Method.scope (.ref keyId a) m.blocks.size],rfl⟩
  · rw [← scopes]
    exact List.suffix_refl _
  · intro r keep
    exact (Object.holes_at (bound r keep) (j+1)).trans
      ((env (a := a) ready j).prior _ (bound r keep)).symm
  · dsimp only
    iintro H
    imod collect (a := a) (j := j) ready $$ H with W
    imodintro
    iframe

theorem finish : Closing := by
  intro γ m s xs a key z code k args vs D init endAt paid path
  have lo : D.Laws γ site := laws
  obtain ⟨last,spec⟩ := endpoint (lo.cleanup init endAt paid)
  have ready : Ready z.state.val s z.rest := endAt.stop.seen.owns.1
  have same : z.state.val.scopes = m.scopes := endAt.history.scopes
  let o := LifetimeGrowth.outside m (footprint s xs)
  have bound : ∀ r, o.protects r → r < z.state.val.blocks.size :=
    fun r p => by rw [z.state.property]; exact p.1
  have head : IndexedCut γ program o ⟨code,args,.fall,m⟩
      ⟨tail k,vs,.fall,active z.state.val s a (z.paid+1)⟩
      (representation γ s xs) iprop(tickets γ (parameter z.state.val s) ∗
        representation γ s z.rest) [] := by
    refine ⟨?_,⟨List.suffix_refl _,?_,?_⟩,?_⟩
    · rw [JointLoop.Model.tested,JointLoop.Model.store,Method.padded_add,fee] at path
      exact path
    · refine ⟨[{},Method.scope (.ref keyId a) z.state.val.blocks.size],?_⟩
      change _ ++ m.scopes = _ :: _ :: z.state.val.scopes
      rw [same]; rfl
    · intro r keep
      exact ((env (a := a) ready (z.paid+1)).prior _ (bound r keep)).trans
        (endAt.history.outside r keep.2)
    · have update : heap γ m ∗ representation γ s xs ⊢ |==>
          (heap γ z.state.val ∗ representation γ s z.rest) := endAt.history.update
      dsimp only
      iintro H
      imod update $$ H with ⟨W,R⟩
      imod issue (a := a) (j := z.paid+1) ready $$ W with ⟨W,T⟩
      imodintro
      iframe
  have back := release (γ := γ) (a := a) (o := o) (k := k) (vs := vs)
    (j := z.paid+1) ready same bound
  have closed := head.bind (back.frame (representation γ s z.rest))
  refine ⟨spec,?_,?_⟩
  · rw [JointLoop.Model.returned,JointLoop.Model.finalCount,fee]
    change To program _ (.live k (.unit::vs) (Method.padded z.state.val (1+(z.paid+1))))
    rw [Nat.add_comm 1 (z.paid+1)]
    exact closed.path
  · rw [JointLoop.Model.returned,JointLoop.Model.finalCount,fee,← last]
    change heap γ m ∗ representation γ s xs ⊢ |==>
      (heap γ (Method.padded z.state.val (1+(z.paid+1))) ∗ representation γ s z.rest)
    rw [Nat.add_comm 1 (z.paid+1)]
    have transfer := closed.change
    dsimp only at transfer
    iintro H
    imod transfer $$ H with ⟨W,-,R⟩
    imodintro
    iframe

end Composed

#print axioms Hand.finish
#print axioms Composed.selfSlot
#print axioms Composed.issue
#print axioms Composed.collect
#print axioms Composed.release
#print axioms Composed.finish
end Theseus.Tests.Interaction
