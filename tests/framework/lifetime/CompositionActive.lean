import CompositionExamples

namespace Composition
open Theseus Framework Logic RollbackTrace Framework.LifetimeComposition Library.Recovery

/-- In the selected failed parent the current Inner call is inside
    destruction. Outer remains live and on the real instruction stack.
    This exposes the point before the assignment, the subsequent body
    effect and the end of the call without counting the suffix twice. -/
theorem insideInner :
    ∃ (x y parent : Ticket) (ex : ExceptionObject) (k : Code) (vs : Stack)
        (m mid out : Memory) (f : Definition body) (b : Block) (effect : Memory),
      x.dtor = "_ZN5InnerD1Ev" ∧ y.dtor = "_ZN5OuterD1Ev" ∧
      parent.dtor = "_ZN10NestedPairD1Ev" ∧
      let suffix := y.instr :: .endObject (.loc parent.addr) :: .propagate ex :: k
      let running := destroying m x.addr b
      let code := Instr.exec f.fn.body :: .endCall f.key .void :: barrier f.fn.nonThrowing
        (.drop :: .destroyMembers (.loc x.addr) :: barrier f.fn.nonThrowing suffix)
      let start := State.live (x.instr :: suffix) vs m
      let current := State.live code vs running
      Segment body (initial body) start [.adopted y,.adopted x] ∧
      Step body .all start current ∧ Segment body start current [.entered x] ∧
      running.blocks[x.addr.block]? = some (some {b with phase := .destroying}) ∧
      y.Eligible running ∧ ¬x.Eligible running ∧ running.blocks[x.addr.block]? ≠ some none ∧
      f.key = x.dtor ∧ Exec body f.fn.body running effect ∧ effect.actions = [] ∧
      effect.leave.memberActions (.loc x.addr) = [] ∧
      To body current (.live suffix vs mid) ∧ Ended mid x ∧ y.Eligible mid ∧
      Segment body (.live suffix vs mid)
        (.live (.endObject (.loc parent.addr) :: .propagate ex :: k) vs out) [.entered y] ∧
      Ended out x ∧ Ended out y := by
  obtain ⟨_,_,_,_,_,_,xs,lost,ex,_,_,_,_,_,_,_,first,_,adopted,ordered,labels,_⟩ :=
    failedBody.cut
  have n : xs.length = 2 := by
    simpa [Failure.names] using congrArg List.length labels.called
  have l : lost.length = 1 := by
    simpa [Failure.names] using congrArg List.length labels.skipped
  obtain _|⟨parent,_|⟨_,_⟩⟩ := lost <;> try simp at l
  obtain _|⟨x,_|⟨y,_|⟨_,_⟩⟩⟩ := xs <;> try simp at n
  have calls : [x.dtor,y.dtor] = ["_ZN5InnerD1Ev","_ZN5OuterD1Ev"] := labels.called
  have names := List.cons.inj calls
  have failed : [parent.dtor] = ["_ZN10NestedPairD1Ev"] := labels.skipped
  obtain ⟨k,vs,m,_,out,_,_,_,_,queue,sweep,_⟩ := ordered.single
  obtain ⟨mid,leaf,ready,_,_,steps⟩ := sweep.active
  let suffix := y.instr :: .endObject (.loc parent.addr) :: .propagate ex :: k
  obtain ⟨f,b,effect,key,before,active,step,entry,stmt,quiet,empty,_,tail⟩ := leaf.cut suffix vs
  obtain ⟨live,invalid,allocated⟩ := sweep.suspended before
  refine ⟨x,y,parent,ex,k,vs,m,mid,out,f,b,effect,names.1,(List.cons.inj names.2).1,
    (List.cons.inj failed).1,(first.trans adopted).trans queue,step,entry,active,
    live y (.head _),invalid,allocated,key,stmt,quiet,empty,tail,leaf.ended,
    ready y (.head _),(steps _ vs).2,sweep.once.2 x (.head _),sweep.once.2 y (.tail _ (.head _))⟩

#print axioms insideInner
end Composition
