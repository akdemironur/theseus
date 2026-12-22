import UniqueBodyEdit
import UniqueEquivalent
import tests.framework.KernelDeps

namespace TransferCheck
open Theseus Logic Framework.SpecCheck Library.Unique

/-- The same credit leaves both executables. Only one leaves a live allocation. -/
theorem distinguish :
    transfer.Legal start ∧ source.Actual start done ∧ Dropped.source.Actual start leak ∧
    source.result done = Dropped.source.result leak ∧
    ¬source.Actual start leak ∧ ¬Dropped.source.Actual start done ∧
    transfer.observe start done ∧ ¬transfer.observe start leak := by
  obtain ⟨legal,_,actual,_⟩ := Dropped.failsDisposal
  refine ⟨legal,(originalReply start legal done).mpr rfl,actual,rfl,noLeak,?_,⟨rfl,rfl⟩,?_⟩
  · intro h
    have eq := (Dropped.replies start legal done).mp h
    cases eq
  · exact fun h => Bool.false_ne_true h.2

/-- All allowed executions agree on the two observables. No correspondence
between physical addresses in different executions is assumed. -/
theorem compareAll (i : Input) (legal : transfer.Legal i) (r : Reply) :
    (source.Actual i r ↔ Readopted.source.Actual i r) ∧
    (source.Actual i r → ¬Dropped.source.Actual i r) := by
  refine ⟨(Readopted.unchanged i legal r).symm, ?_⟩
  rw [originalReply i legal r, Dropped.replies i legal r]
  rintro rfl h
  cases h

/-- Swapping the acceptance conditions cannot work even with a larger search bound. -/
theorem rejectsCleanup : ¬Cover.Tree Dropped.program accepts (initial Dropped.program) [] := by
  intro tree
  obtain ⟨w,o,path⟩ := Dropped.complete.realized
  obtain ⟨rfl,j,rfl⟩ := Dropped.outcome path
  have wanted := tree.every path
  change false = true at wanted
  contradiction

theorem rejectsLeak :
    ¬Cover.Tree Readopted.program Dropped.abandoned (initial Readopted.program) [] := by
  intro tree
  obtain ⟨w,o,path⟩ := Readopted.complete.realized
  obtain ⟨rfl,j,rfl⟩ := Readopted.outcome path
  have wanted := tree.every path
  change false = true at wanted
  contradiction

open Lean Tests

set_option maxHeartbeats 16000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let blocked := [`UniqueWitness, `Theseus.Library.Unique.Witness, `Theseus.Library.Execution]
  for mod in blocked do
    if env.header.moduleNames.contains mod then throwError "witness import {mod}"
  let separate := [``run, ``initial_sound, `Theseus.Library.Execution, `Theseus.Applications.Owner]
  let coverage := [``Cover.sound, ``Cover.build, ``successors_complete]
  let paths := [``observedReply, ``Cover.Tree.realized, ``Cover.Tree.every, ``events, ``transfer] ++ coverage
  checkPass env [``Dropped.refutation] (`TransferCheck.Readopted :: ``closed :: separate)
    ([``Dropped.failsDisposal, ``Dropped.program, ``Dropped.complete, ``refuted] ++ paths)
  checkPass env [``Readopted.sameDisposal] (`TransferCheck.Dropped :: ``closed :: separate)
    ([``Readopted.program, ``Readopted.complete, ``Readopted.replies] ++ paths)
  checkPass env [``Readopted.correct] (`TransferCheck.Dropped :: separate)
    ([``Readopted.unchanged, ``correct, ``originalReply, ``allHistories, ``programA, ``Readopted.program] ++ paths)
  for (root,full) in [(``Dropped.terminates, ``Dropped.complete),(``Readopted.terminates, ``Readopted.complete)] do
    checkPass env [root] separate (full :: ``Cover.Tree.finite :: coverage)
  checkPass env [``rejectsCleanup, ``rejectsLeak] separate
    [``Dropped.outcome, ``Readopted.outcome, ``Cover.Tree.realized, ``Cover.Tree.every]
  checkPass env [``distinguish, ``compareAll] separate
    [``originalReply, ``Dropped.failsDisposal, ``Dropped.replies, ``Readopted.unchanged, ``noLeak]

#print axioms Cover.Tree.realized
#print axioms observedReply
#print axioms originalReply
#print axioms Dropped.complete
#print axioms Dropped.terminates
#print axioms Dropped.outcome
#print axioms Dropped.replies
#print axioms Dropped.failsDisposal
#print axioms Dropped.refutation
#print axioms Readopted.complete
#print axioms Readopted.terminates
#print axioms Readopted.outcome
#print axioms Readopted.replies
#print axioms Readopted.unchanged
#print axioms Readopted.correct
#print axioms Readopted.sameDisposal
#print axioms distinguish
#print axioms compareAll
#print axioms rejectsCleanup
#print axioms rejectsLeak
end TransferCheck
