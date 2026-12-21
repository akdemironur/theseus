import tests.framework.KernelDeps
import MixedLink
import MixedWitness

namespace Theseus.Tests.MixedAudit
open Lean Framework.Automatic Applications.Mixed MixedList MixedSource
set_option maxHeartbeats 6000000

def actions (w : List RollbackTrace.Event) : List (String × Value) :=
  w.filterMap fun
    | .entered t => some (t.dtor, .loc t.addr)
    | .adopted _ => none

variable {V : Class.Realization Chains.shape} {W : Class.Realization Owner.shape}
  {m : Memory} {rest : List Scope}

/-- In the final client frame the queued calls are exactly those seen
    by an independent all-choice walk. This states existence. -/
theorem realized (frame : Frame (tables V W).book finalItems rest 21 m) :
    ∃ word, RollbackTrace.Walk program .all (initial program) word (.final (.normal 42)) ∧
      m.actions = actions word ∧ (tables V W).charge finalItems = 6 :=
  ⟨MixedWitness.order,MixedWitness.trace,(interleaving V W frame).1,
    (interleaving V W frame).2.1⟩

theorem rejectGrouped (frame : Frame (tables V W).book finalItems rest 21 m) :
    m.actions ≠ [(Chains.shape.dtor,.loc ⟨7,0⟩),(Chains.shape.dtor,.loc ⟨1,0⟩),
      (Owner.shape.dtor,.loc ⟨4,0⟩)] := by
  rw [(interleaving V W frame).1]
  intro bad
  exact (by decide : Owner.shape.dtor ≠ Chains.shape.dtor)
    (congrArg Prod.fst (List.cons.inj (List.cons.inj bad).2).1)

#print axioms MixedTable.tagged
#print axioms MixedTable.scope
#print axioms MixedTable.charge
#print axioms MixedTable.coverage
#print axioms MixedTable.resources
#print axioms MixedTable.remaining
#print axioms MixedList.project
#print axioms MixedList.insert
#print axioms MixedList.interleaving
#print axioms MixedList.live
#print axioms MixedList.cleanup
#print axioms MixedList.lostOwner
#print axioms MixedList.garbage
#print axioms MixedList.wrongTag
#print axioms MixedList.firstStep
#print axioms MixedLink.aggregate
#print axioms MixedLink.chain
#print axioms MixedLink.closure
#print axioms MixedLink.relocated
#print axioms MixedLink.owner
#print axioms MixedLink.complete
#print axioms realized
#print axioms rejectGrouped

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let privateNames := [`Theseus.Tests.MixedLink,`Theseus.Tests.MixedWitness,
    `Theseus.Applications.Nodes,`Theseus.Applications.Owner,``header,
    ``Library.Execution.witness,``RollbackTrace.record]
  checkPass env [``MixedList.client] privateNames [``program,``Together.provider,
    ``Together.destroy,``Table.Destructor.sum,``Table.Destructor.all,
    ``Table.Inclusion.inl,``Table.Inclusion.inr,``Class.DefaultCtor,``Class.Query,
    ``Class.IntCall,``Run.normal]
  checkPass env [``MixedList.live] privateNames [``MixedTable.coverage,``MixedTable.disjoint]
  checkPass env [``MixedList.cleanup] privateNames [``MixedTable.remaining,``Remaining.empty]
  checkPass env [``MixedLink.safe] [``MixedLink.reachable,``Library.Execution.witness,
      `Theseus.Tests.MixedWitness,``RollbackTrace.record]
    [``MixedLink.aggregate,``MixedLink.chain,``MixedLink.construct,``MixedLink.observe,
      ``MixedLink.destroy,``MixedLink.shift,``MixedList.client,``Applications.Nodes.implementation,
      ``Complete.verified,``Logic.VerifiedMain.normal]
  let hide := [`Theseus.Tests.MixedList,`Theseus.Tests.MixedLink,``header,``Logic.VerifiedMain]
  checkPass env [``MixedWitness.trace] hide [``program,``RollbackTrace.record_sound]
  checkPass env [``MixedWitness.released] hide [``program,``AllocationTrace.record_sound]
  checkPass env [``realized] [] [``MixedWitness.trace,``MixedList.interleaving]
  checkPass env [``MixedLink.exactResult] [] [``MixedLink.complete,``MixedLink.reachable,
    ``Logic.VerifiedMain.only]

end Theseus.Tests.MixedAudit
