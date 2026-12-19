-- Appended to the dependency traversal from tests/LogicDependencies.lean.
-- The proof and its translation were elaborated before importing this audit.
set_option maxHeartbeats 40000000
run_cmd Lean.Elab.Command.liftCoreM do
  let header := (← getEnv).header
  for mod in header.moduleNames, data in header.moduleData do
    if mod == `Client || mod == `GuardFamily || mod == `ReverseOpen || mod == `QueueOpen ||
        mod == `DynamicOpen || mod == `UniqueOpen || mod == `ListOpen || mod == `SearchOpen ||
        mod == `RingOpen || mod == `RefarrayOpen || mod == `MiniOpen || mod == `HistoryOpen ||
        mod == `FifoOpen then
      audit s!"all declarations of {mod}" (data.constants.toList.map (·.name)) [] []
  -- Generated legacy proofs must stay independent of the new applications.
  let bounded := [`Theseus.Applications, `Theseus.Framework] ++
    [``Theseus.run, ``Theseus.traverse, ``Theseus.explore, ``Theseus.Steps,
    `Theseus.RollbackTrace.record, `Theseus.AllocationTrace.record,
    `Theseus.CoreLife.ground, `Theseus.CoreLife.Accepted,
    `Theseus.Fixture, `Theseus.Lifetime, `Theseus.Examples, `Theseus.Logic.restore]
  let exclusion := bounded ++ [``Reaches, ``OutcomeOf, ``RollbackTrace.Walk, ``adequacy]
  let body := ``Campaign.implementation
  let caller := ``Campaign.caller
  let p := ``Campaign.program
  if header.moduleNames.contains `FifoOpen then
    let noSearch := `Theseus.Library.Concurrent.Scheduler :: exclusion
    importBarrier [`FifoOpen]
      [`Theseus.Library.Queue.Implementation,`Theseus.Library.Queue.Library,
       `Theseus.Library.Concurrent.Program,`Theseus.Library.Concurrent.FifoLink,
       `Theseus.Library.Concurrent.Scheduler,`Theseus.Library.Concurrent.ScheduleWorkers]
    audit "FIFO body" [body] (caller :: ``VerifiedMain :: noSearch)
      [p,`Theseus.Library.Queue.certified,`Campaign.header,`Theseus.Header.Linked,
       `Theseus.Library.Queue.push_certified,`Theseus.Library.Queue.pop_certified,
       `Theseus.Library.Queue.construct_certified,`Theseus.Library.Queue.destroy_certified]
    audit "FIFO caller" [caller] (body :: `Theseus.Library.Queue.certified ::
        `Theseus.Library.Queue.concrete :: `Campaign.header :: noSearch)
      [p,`Campaign.entry,`Theseus.Library.Concurrent.FIFO.verify,`Theseus.Library.Concurrent.Setup.pre,
       `Theseus.Library.Concurrent.Setup.cleanup,`Theseus.Library.Concurrent.FIFO.result,
       `Theseus.Library.Queue.CertifiedSpec]
  else if header.moduleNames.contains `HistoryOpen then
    audit "history body" [body] (caller :: ``VerifiedMain :: exclusion)
      [p,`Theseus.Library.Mini.implementation,`Campaign.header,`Theseus.Header.Linked,
       `Theseus.Library.Mini.History.implementation,`Theseus.Library.Mini.Push.implementation,
       `Theseus.Library.Mini.Reserve.implementation,`Theseus.Library.Mini.Relocate.implementation,
       `Theseus.Library.Mini.destructor]
    audit "history caller" [caller] (body :: `Theseus.Library.Mini.implementation ::
      `Theseus.Library.Mini.History.implementation :: `Theseus.Library.Mini.concrete ::
      `Theseus.Library.Mini.library :: `Campaign.header :: exclusion)
      [p,`Theseus.Library.Mini.History.verify,`Theseus.Library.Mini.History.sequence,
       `Theseus.Library.Mini.History.command_rule,`Theseus.Library.Mini.History.rollback,
       `Theseus.Library.Mini.History.Trace.capacity,`Theseus.Library.Mini.Caller.fill,
       `Theseus.Library.Mini.Caller.close,`Theseus.Library.EmptyScope.reclaimed,``VerifiedMain]
  else if header.moduleNames.contains `MiniOpen then
    audit "vector body" [body] (caller :: ``VerifiedMain :: exclusion)
      [p,`Theseus.Library.Mini.implementation,`Campaign.header,`Theseus.Header.Linked,
       `Theseus.Library.Mini.Push.implementation,`Theseus.Library.Mini.Reserve.implementation,
       `Theseus.Library.Mini.Relocate.implementation,`Theseus.Library.Mini.destructor]
    audit "vector caller" [caller] (body :: `Theseus.Library.Mini.implementation ::
      `Theseus.Library.Mini.concrete :: `Theseus.Library.Mini.library :: `Campaign.header :: exclusion)
      [p,`Theseus.Library.Mini.Caller.verify,`Theseus.Library.Mini.Caller.rollbackRule,
       `Theseus.Library.Mini.Caller.copyAttemptRule,`Theseus.Library.Mini.Caller.moveAttemptRule,
       `Theseus.Library.Mini.Caller.caught,`Theseus.Library.Mini.Caller.aliasPush,
       `Theseus.Library.Mini.Caller.successfulMove,`Theseus.Library.Mini.Caller.reserves,
       `Theseus.Library.Mini.Caller.close,`Theseus.Library.EmptyScope.reclaimed,``VerifiedMain]
  else if header.moduleNames.contains `RefarrayOpen then
    audit "reference array body" [body] (caller :: ``VerifiedMain :: exclusion)
      [p,`Theseus.Library.RefArray.generic,`Theseus.Library.RefArray.algorithm,
       `Theseus.Library.RefArray.operations,`Theseus.Library.RefArray.setup_link,
       `Theseus.Library.RefArray.selected,`Campaign.header,`Theseus.Header.Linked]
    audit "reference array caller" [caller] (body :: `Theseus.Library.RefArray.implementation ::
      `Theseus.Library.RefArray.generic :: `Theseus.Library.RefArray.concrete ::
      `Theseus.Library.RefArray.library :: `Campaign.header :: exclusion)
      [p,`Theseus.Library.RefArray.Caller.verify,`Theseus.Library.RefArray.Caller.exchange_many,
       `Theseus.Library.RefArray.Caller.access,`Theseus.Library.RefArray.Caller.close,
       `Theseus.Library.RefArray.Caller.reclaimed,`Theseus.Logic.Indexed.Invocation.template1,
       ``VerifiedMain]
  else if header.moduleNames.contains `RingOpen then
    audit "ring body" [body] (caller :: ``VerifiedMain :: exclusion)
      [p,`Theseus.Library.Ring.api,`Campaign.header,`Theseus.Header.Linked,
       `Theseus.Library.Ring.construct_spec,`Theseus.Library.Ring.push_spec,
       `Theseus.Library.Ring.pop_spec,`Theseus.Library.Ring.destroy_spec]
    audit "ring caller" [caller] (body :: `Theseus.Library.Ring.api ::
      `Theseus.Library.Ring.concrete :: `Theseus.Library.Ring.library ::
      `Theseus.Library.Ring.recover :: `Campaign.header :: exclusion)
      [p,`Theseus.Library.Ring.Client.verifyHistory,`Theseus.Library.Ring.Client.pushMany,
       `Theseus.Library.Ring.Client.finalPop,`Theseus.Library.Ring.Client.sweep,
       `Theseus.Library.Ring.Model.window,`Theseus.Library.Ring.View.own,``VerifiedMain]
  else if header.moduleNames.contains `SearchOpen then
    audit "search body" [body] (caller :: ``VerifiedMain :: exclusion)
      [p,`Theseus.Library.Search.implementation,`Campaign.header,`Theseus.Header.Linked,
       `Theseus.Library.Search.Raw.run,`Theseus.Library.Search.Objects.run,
       `Theseus.Library.Search.Traversal.run]
    audit "search caller" [caller] (body :: `Theseus.Library.Search.implementation ::
      `Theseus.Library.Search.generic :: `Theseus.Library.Search.library :: `Campaign.header :: exclusion)
      [p,`Theseus.Library.Search.Caller.verify,`Theseus.Library.Search.Spec.framed,
       `Theseus.Library.Search.Caller.cleanup,`Theseus.Library.Search.Caller.reclaimed,
       `Theseus.Logic.Indexed.Invocation.template2,``VerifiedMain]
  else if header.moduleNames.contains `ListOpen then
    audit "list body" [body] (caller :: ``VerifiedMain :: exclusion)
      [p,`Theseus.Library.IntList.implementation,`Campaign.header,`Theseus.Header.Linked]
    audit "list caller" [caller] (body :: `Theseus.Library.IntList.implementation ::
      `Theseus.Library.IntList.concrete :: `Campaign.header :: exclusion)
      [p,`Theseus.Library.IntList.Client.verify,`Theseus.Library.IntList.Caller.script,
       `Theseus.Library.IntList.Caller.clear,`Theseus.Library.IntList.Caller.reverse,
       `Theseus.Library.IntList.Caller.leave,`Theseus.Library.IntList.Caller.early,``VerifiedMain]
  else if header.moduleNames.contains `UniqueOpen then
    audit "owner body" [body] (caller :: ``VerifiedMain :: exclusion)
      [p,`Theseus.Library.Unique.implementation,`Campaign.header,`Theseus.Header.Linked]
    audit "owner caller" [caller] (body :: `Theseus.Library.Unique.implementation ::
      `Theseus.Library.Unique.concrete :: `Campaign.header :: exclusion)
      [p,`Theseus.Library.Unique.Caller.Complete.verified,`Theseus.Library.Unique.Caller.make,
       `Theseus.Library.Unique.Destroy.leave,`Theseus.Library.Unique.Caller.read_get,``VerifiedMain]
  else if header.moduleNames.contains `DynamicOpen then
    audit "dynamic body" [body] (caller :: ``VerifiedMain :: exclusion)
      [p,`Theseus.Library.Dynamic.reverse_spec,`Theseus.Library.Reverse.implementation,
       `Campaign.header,`Theseus.Header.Linked]
    audit "dynamic caller" [caller] (body :: `Theseus.Library.Reverse.implementation ::
      `Theseus.Library.Dynamic.reverse_spec :: `Campaign.header :: exclusion)
      [p,`Theseus.Library.Dynamic.Client.verify,`Theseus.Library.Dynamic.new_array,
       `Theseus.Library.Dynamic.array_allocated,`Theseus.Library.Dynamic.Allocated.issue,
       `Theseus.Library.Reverse.Client.invoke_expr,`Theseus.Library.Dynamic.delete_rule,
       `Theseus.Library.Reverse.Client.cleanup_regions,``VerifiedMain]
  else if header.moduleNames.contains `QueueOpen then
    audit "queue body" [body] (caller :: ``VerifiedMain :: exclusion)
      [p,`Theseus.Library.Queue.implementation,`Campaign.header,`Theseus.Header.Linked]
    audit "queue caller" [caller] (body :: `Theseus.Library.Queue.implementation ::
        `Theseus.Library.Queue.concrete :: `Campaign.header :: exclusion)
      [p,`Theseus.Library.Queue.Client.verify,`Theseus.Library.Queue.Client.script,
       `Theseus.Logic.Indexed.Apply.use,`Theseus.Logic.Indexed.retire_array,``VerifiedMain]
  else if header.moduleNames.contains `ReverseOpen then
    audit "reverse body" [body] (caller :: ``VerifiedMain :: exclusion)
      [p,`Theseus.Library.Reverse.implementation,`Theseus.Logic.Indexed.slice]
    audit "reverse caller" [caller] (body :: `Theseus.Library.Reverse.implementation :: exclusion)
      [p,`Theseus.Library.Reverse.Client.generated,`Theseus.Logic.Indexed.Rule.frame,
       `Theseus.Logic.Indexed.Rule.use,`Theseus.Logic.Indexed.retire_array,``VerifiedMain]
  else
    audit "body" [body] (caller :: ``VerifiedMain :: exclusion) [p,``point]
    audit "open client" [caller] (body :: `Campaign.increment :: `Theseus.Logic.Guard.attempt_verified
      :: `Theseus.Logic.Guard.attempt_body :: exclusion) [p,``Triple.use,``VerifiedMain]
  let independent := [``VerifiedMain,``adequacy,``Triple,``Segment,``Theseus.explore,``Theseus.traverse]
  if header.moduleNames.contains `FifoOpen then
    let noSearch := `Theseus.Library.Concurrent.Scheduler :: bounded
    audit "FIFO closed" [``Campaign.verified] noSearch [p,caller,body,``wp,``world]
    audit "FIFO adequacy" [``Campaign.safe] noSearch
      [``Campaign.verified,`Theseus.Library.Concurrent.Verified.adequacy,
       `Theseus.Library.Concurrent.Race.Trace.raceFree]
    audit "FIFO prefixes" [`Campaign.linearized] noSearch
      [``Campaign.verified,`Theseus.Library.Concurrent.Verified.prefix,
       `Theseus.Library.Concurrent.FIFO.refinement,`Theseus.Library.Concurrent.FIFO.capacity,
       `Theseus.Library.Concurrent.FIFO.linearizes]
    audit "FIFO completed scripts" [`Campaign.finished] noSearch
      [``Campaign.verified,`Theseus.Library.Concurrent.Verified.joined,
       `Theseus.Library.Concurrent.FIFO.Entry.afterJoins,
       `Theseus.Library.Concurrent.FIFO.joined,`Theseus.Library.Concurrent.FIFO.scripts]
    audit "FIFO teardown" [`Campaign.cleaned] noSearch
      [``Campaign.verified,`Theseus.Library.Concurrent.FIFO.teardown,
       `Theseus.Library.Concurrent.Verified.recover,`Theseus.Library.Concurrent.Setup.cleanup]
    audit "FIFO observations" [`Campaign.observed] noSearch
      [``Campaign.verified,`Theseus.Library.Concurrent.Verified.outcome,
       `Theseus.Library.Concurrent.History.Schedule.conservation]
    for name in [``Campaign.witness,`Campaign.witness2,`Campaign.witness3,`Campaign.witness4] do
      if (← getEnv).contains name then
        audit "FIFO scheduler witness" [name] (caller :: body ::
            `Theseus.Library.Concurrent.Verified :: independent)
          [p,`Theseus.Library.Concurrent.Scheduler.run,`Theseus.Library.Concurrent.Path]
  else
    audit "closed" [``Campaign.verified] exclusion [p,caller,body,``Linked.close,``wp,``world]
    audit "adequacy" [``Campaign.safe] bounded [``Campaign.verified,``adequacy]
    audit "fixed witness" [``Campaign.witness] independent [p,``initial_sound,``Theseus.run]
  if header.moduleNames.contains `DynamicOpen || header.moduleNames.contains `UniqueOpen ||
      header.moduleNames.contains `ListOpen then
    audit "allocation witness" [`Campaign.disposal] independent [p,``Theseus.run,
      `Theseus.AllocationTrace.record_sound,`Theseus.AllocationTrace.observe,`Theseus.step_sound]
  if header.moduleNames.contains `GuardFamily then
    audit "alternate witness" [`Campaign.witness2] independent [p,``successors_sound,``Theseus.run]
    audit "resumption" [`Campaign.observed] bounded
      [p,`Theseus.Logic.guardCut,`Theseus.Logic.restore_exactly_once,``RollbackTrace.observe]
