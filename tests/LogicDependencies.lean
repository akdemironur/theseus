import Theseus.SDK
import Lean

/-! The SDK audit follows all checked rule definitions, including private
ones. The separate research checkout runs its original dependency tests. -/
/-! Development checks on checked declarations. The standalone replay
checker and the installed proof library do not import this module. -/
namespace Theseus.ProofAudit
open Lean

private def blockedBy (banned : NameSet) : Name → Bool
  | .anonymous => banned.contains .anonymous
  | n@(.str p _) | n@(.num p _) => banned.contains n || blockedBy banned p

/-- Follow types, proof terms, opaque bodies and constructor types. Bans
apply to prefixes, while module isolation uses exact declaration names. -/
def audit (label : String) (roots banned required : List Name)
    (isolated : NameSet := {}) : CoreM Unit := do
  if roots.isEmpty then throwError "{label} has no declarations to check"
  let env := (← getEnv).checked.get
  let blocked := NameSet.ofList banned
  let mut seen : Std.HashSet Name := {}
  let mut todo := roots
  while let c :: more := todo do
    todo := more
    if seen.contains c then continue
    seen := seen.insert c
    if isolated.contains c || blockedBy blocked c then
      throwError "{label} depends on {c}"
    let some info := env.find? c | throwError "unknown declaration {c}"
    if let .axiomInfo _ := info then
      unless [``propext,``Classical.choice,``Quot.sound].contains c do
        throwError "{label} depends on unapproved assumption {c}"
    todo := info.type.getUsedConstants.toList ++ todo
    if let some value := info.value? (allowOpaque := true) then
      todo := value.getUsedConstants.toList ++ todo
    if let .inductInfo ind := info then todo := ind.ctors ++ todo
  for c in required do
    unless seen.contains c do throwError "{label} no longer uses {c}"

/-- Check the imported modules too. An unused implementation proof would
escape a test following just the proof terms. -/
def importBarrier (roots forbidden : List Name) : CoreM Unit := do
  let header := (← getEnv).header
  let mut imports : Std.HashMap Name (Array Import) := {}
  for mod in header.moduleNames, data in header.moduleData do
    imports := imports.insert mod data.imports
  let mut seen : NameSet := {}
  let mut todo := roots
  while let mod :: rest := todo do
    todo := rest
    if seen.contains mod then continue
    seen := seen.insert mod
    if forbidden.contains mod then
      throwError "abstract clients {roots} import implementation or witness module {mod}"
    let some direct := imports[mod]? | throwError "missing module {mod}"
    for imp in direct do
      todo := imp.module :: todo

end Theseus.ProofAudit

open Lean Theseus Theseus.Logic Theseus.Framework Theseus.ProofAudit

private def bounded : List Name :=
  [`Theseus.coalesce, `Theseus.Coalesce, `Theseus.StateMatch, `Theseus.AllocationTrace.record,
   ``Theseus.run, `Theseus.traverse, `Theseus.explore, `Theseus.Steps,
   `Theseus.RollbackTrace.record, `Theseus.CoreLife.ground, `Theseus.CoreLife.Accepted,
   `Theseus.CoreLife.Examples, `Theseus.Fixture, `Theseus.Lifetime, `Theseus.Examples,
   `Theseus.TraceCheck, `Theseus.RollbackCheck]

private def executions := [``Reaches, ``OutcomeOf, ``RollbackTrace.Walk, `Theseus.Ledger.Walk]

set_option maxRecDepth 4096
set_option maxHeartbeats 10000000

run_cmd Lean.Elab.Command.liftCoreM do
  let header := (← getEnv).header
  let mut positive := []
  let mut negative : NameSet := {}
  for mod in header.moduleNames, data in header.moduleData do
    if [`Theseus.Applications, `Theseus.Trial, `Theseus.Terminal, `Theseus.Frontend,
        `Theseus.Repairability, `Theseus.Framework.Automatic, `Theseus.ProofAudit, `tests].any (·.isPrefixOf mod) then
      throwError "Unexpected module in the proof SDK: {mod}"
    unless [`Theseus.Framework, `Theseus.Library, `Theseus.Logic, `Theseus.Header,
            `Theseus.Declarations, `Theseus.Interface, `Theseus.SDK].any (·.isPrefixOf mod) do continue
    for decl in data.constants do
      -- Policy itself has both constructors. Reject use at the rule site.
      let fixed := fun (e : Lean.Expr) => e.getUsedConstants.contains ``Policy.fixed
      if fixed decl.type || (decl.value? (allowOpaque := true)).any fixed then
        throwError "{decl.name} directly selects the fixed policy"
      if mod == `Theseus.Framework.Counterexample then
        negative := negative.insert decl.name
      else
        positive := decl.name :: positive
  importBarrier [`Theseus.SDK]
    [`Theseus.ModelLaws, `Theseus.ArrayLaws, `Theseus.CallChains, `Theseus.ClassStorage,
     `Theseus.FloatLaws, `Theseus.MemoryLaws, `Theseus.OrderLaws, `Theseus.PlacementUnwind,
     `Theseus.ReplacementLaws, `Theseus.ScalarPrefix, `Theseus.ScopeLaws, `Theseus.SemanticLaws,
     `Theseus.ShuffleLaws, `Theseus.UnionLaws]
  importBarrier [`Theseus.ControlSteps, `Theseus.MemoryOps] [`Theseus.MemoryRules, `Theseus.MemoryLaws]
  importBarrier [`Theseus.Framework.DirectCall, `Theseus.Logic.SegmentSound,
    `Theseus.Framework.FieldSteps, `Theseus.Library.Unique.Asset, `Theseus.Framework.Inspect]
    [`Theseus.Framework.Counterexample, `Theseus.Framework.ScalarInfer, `Theseus.Framework.MutableInfer,
     `Theseus.Framework.ActivationMode, `Theseus.Explore, `Theseus.Traversal, `Theseus.MemberRollback]
  let libraries := header.moduleNames.toList.filter (`Theseus.Library).isPrefixOf
  let fields := [`Theseus.Library.Method, `Theseus.Library.Direct, `Theseus.Library.PointerLocal,
    `Theseus.Library.StableLocal, `Theseus.Library.Dynamic.Delete, `Theseus.Library.Dynamic.Storage]
  importBarrier [`Theseus.Framework.FieldSteps] (libraries.filter (!fields.contains ·))
  importBarrier [`Theseus.Framework.ReceiverField]
    (libraries.filter (![ `Theseus.Library.Method, `Theseus.Library.Direct ].contains ·))
  importBarrier [`Theseus.Framework.DirectCall]
    (libraries.filter (· != `Theseus.Library.Reverse.ClientArray))
  audit "Universal proofs" positive bounded
    [``CoreLife.mem_outgoing, ``Segment.trans, ``Arguments.call3, ``Eval.postinc, ``Arguments.catchInt] negative
  audit "Refutation rules" negative.toList [``Theseus.run]
    [``Reaches, ``Counterexample.check, ``step_sound, ``Behavior.Run]
  logInfo m!"Checked {positive.length} rule declarations and {negative.toList.length} refutation declarations"

run_cmd Lean.Elab.Command.liftCoreM do
  let localRules := bounded ++ executions ++ [``initial, ``VerifiedMain, ``adequacy, `Theseus.Framework.Counterexample]
  audit "All executions" [``To.sound] (bounded ++ executions)
    [``Segment.sound, ``Behavior.MustReach, ``Behavior.exists_run, ``Step, ``Policy.all, ``RollbackTrace.observe]
  if (← getEnv).header.moduleNames.contains `Theseus.Framework.UnaryCall then
    audit "Unary call" [`Theseus.Framework.Unary.implement, `Theseus.Framework.Unary.Contract.call]
      localRules [``Arguments.call1, ``Buffer.Frame.returnTo, ``Buffer.Scalar.enterBound]
  audit "Read-only scalar entry" [``Buffer.Scalar.implement]
    (localRules ++ [`Theseus.Library, ``Buffer.Runs.write, ``Buffer.Direct.Runs.write])
    [``Buffer.Scalar.Body.finish, ``Buffer.Scalar.invoke, ``Buffer.Scalar.enterBound, ``Buffer.Frame.returnTo,
     ``Buffer.Scalar.bindAll, ``Buffer.Scalar.bindOne, ``Buffer.Frame.leave]
  audit "Read-only argument order" [``Buffer.Scalar.Contract.order] (``Buffer.Scalar.implement :: localRules)
    [``Buffer.call_args_order, ``gather, ``Buffer.Scalar.Contract]
  audit "Read-only spatial projection" [``Buffer.Scalar.Contract.call]
    (localRules ++ [`Theseus.Library, ``Buffer.Scalar.implement, ``Buffer.Runs.write, ``Indexed.slice.update])
    [``Buffer.wp_call_args, ``Buffer.Frame.restore, ``Indexed.slice.lookup, ``Buffer.Scalar.Contract]
  audit "Mutable call and cleanup" [``Buffer.Direct.call] localRules
    [``Buffer.Scalar.invoke, ``Buffer.Direct.recover, ``Buffer.Direct.Outside, ``Buffer.Frame.visible,
     ``Buffer.leave, ``To.sound, ``Behavior.MustReach]
  audit "Read, write and preserve neighboring cells"
    [``Buffer.Scalar.Reads.atIndex, ``Buffer.Direct.Runs.write] localRules
    [``Indexed.eval_read, ``Indexed.eval_subscript, ``Indexed.eval_assign, ``Indexed.Slot.frame,
     ``Buffer.Direct.Contents.write, ``Buffer.Frame.write]
  audit "Finite loops" [``Buffer.Direct.Runs.loop, ``Buffer.Scalar.Run.loop] localRules
    [``Segment, ``Step, ``To.choose, ``Segment.trans]
  audit "Direct method, save and clear"
    [``MethodBody.enter, ``MethodBody.saveField, ``MethodBody.writeField, ``MethodBody.savedValue]
    localRules [``Library.Method.enter_checked, ``Library.PointerLocal.declare,
      ``Library.PointerLocal.read, ``MemberSlot.write, ``Library.Method.leave_padded]
  audit "Released permissions" [``Library.Unique.asset.dispose, ``Library.Unique.asset.exclusive,
    ``Library.Unique.asset.borrow, ``Library.Unique.asset.stale] localRules
    [``Indexed.owner_exclusive, ``Indexed.integer, ``Indexed.stale_owner, ``Library.Dynamic.delete_rule]
  audit "Indexed expression rules" [``Indexed.Expression.read,``Indexed.Expression.assign,
     ``Indexed.Rule.frame,``Indexed.replace,``Indexed.write_frame]
    (bounded ++ executions ++ [``initial,``VerifiedMain,``adequacy])
    [``wp,``Step,``Indexed.heap,``Indexed.agreement,``Indexed.Slot.frame,``Indexed.write,
     ``inventory.update,``Indexed.wrong_generation,``Memory.changeScalar,``Memory.initScalar]
  audit "Slice transfer" [``Indexed.fresh_array,``Indexed.retire_array,``Indexed.slice.update,
      ``Indexed.slice.disjoint,``Indexed.Range.one_past]
    (bounded ++ executions ++ [``initial,``VerifiedMain,``adequacy])
    [``Indexed.owner,``Indexed.slice,``inventory.issue,``inventory.retire,``Indexed.slice.focus,
     ``Indexed.write,``Indexed.exclusive,``Memory.offset]
  audit "Live scalar regions" [``Indexed.fresh_region,``Indexed.retire_region,
      ``Indexed.borrow_cannot_free,``Indexed.slice.focus,``Indexed.slice.join,``Indexed.slice.split]
    (bounded ++ executions ++ [``initial,``VerifiedMain,``adequacy])
    [``Indexed.region,``Indexed.region.focus,``Indexed.region.split,``Indexed.region.join,
     ``Indexed.stale_owner,``Iris.pure_soundness,``inventory.issue,``inventory.retire]
  audit "Allocation and release" [``Library.Dynamic.new_scalar,``Library.Dynamic.new_scalar_uninit,
      ``Library.Dynamic.new_uninit,``Library.Dynamic.new_array,``Library.Dynamic.delete,
      ``Library.Dynamic.delete_null,``Library.Dynamic.rollback,``Library.Dynamic.invalid_throws,
      ``Library.Dynamic.cutoff] (bounded ++ executions ++ [``initial,``VerifiedMain,``adequacy])
    [``Step,``Segment,``Memory.leave_dynamic_array,``Library.Dynamic.Clauses.items,
     ``Library.Dynamic.free,``short_array_throws,``Library.Dynamic.Plain.expire]
  importBarrier [`Theseus.Library.Dynamic.Rules]
    [`Theseus.Library.Dynamic.Program,`Theseus.Library.Dynamic.Source,
     `Theseus.Library.Dynamic.Witness,`Theseus.Library.Reverse.Body]
  audit "Dynamic ownership rules" [``Library.Dynamic.new_scalar_rule,
      ``Library.Dynamic.new_scalar_uninit_rule,``Library.Dynamic.new_uninit_rule,
      ``Library.Dynamic.new_array_rule,``Library.Dynamic.delete_rule,
      ``Library.Dynamic.delete_null_rule,``Library.Dynamic.invalid_rule,
      ``Library.Dynamic.Allocated.borrow_cannot_delete]
    (bounded ++ executions ++ [``initial,``VerifiedMain,``adequacy,`Theseus.Library.Dynamic.program])
    [``Step,``Indexed.Rule.lift,``Indexed.Rule.inspect,``Indexed.fresh_region,
     ``Indexed.retire_region,``Indexed.borrow_cannot_free,``Indexed.owner_agreement,
     ``Library.Dynamic.Clauses.prefix_items,``Library.Dynamic.invalid_throws,
     ``Library.Dynamic.delete,``Library.Dynamic.delete_null]
