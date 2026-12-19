/- Included after loading the proof modules and dependency traversal.
The witness and refutation roots are separate from the universal claims. -/
set_option maxHeartbeats 25000000
run_cmd Lean.Elab.Command.liftCoreM do
  let header := (← getEnv).header
  let banned := [`Theseus.run, `Theseus.explore, `Theseus.traverse, `Theseus.Steps, `Theseus.OutcomeOf,
    `Theseus.Reaches, `Theseus.RollbackTrace.Walk, `Theseus.Logic.adequacy,
    `Theseus.Applications, `Theseus.Examples, `Theseus.Trial, `Theseus.Logic.Witnesses]
  for mod in header.moduleNames, data in header.moduleData do
    if [`Allocate, `Nested, `Reading, `PointerMethods, `Construction, `Activation, `Output, `Order].contains mod then
      audit s!"all helpers in {mod}" (data.constants.toList.map (·.name))
        (if mod == `Order then [] else banned) []
  audit "Nested fallthrough" [``checks.nested] banned
    [``checks.nestedheader,``Framework.Fallthrough.scope,``Framework.Fallthrough.branch,
     ``Framework.Fallthrough.resume,``To.leave,``Source.Updates.inc]
  audit "Mixed fields in a scalar allocation" [``checks.allocateSlice] banned
    [``checks.sliceLinked,``Framework.Pair.Selected.ofLink,``Framework.Pair.Allocation.make,
     ``Library.Initializer.two,``Framework.Pair.Allocation.transfer]
  audit "Automatic empty ledger" [``checks.sampled]
    (`checks.measured :: `checks.sampleLink :: banned)
    [``Framework.Automatic.Observation.frame,``Framework.Automatic.vacuumCleanup,
     ``Framework.Automatic.Run.raise,``Framework.Automatic.Command.discard,``checks.thermometer]
  audit "Independent observation" [``checks.sampleVerified] banned
    [``checks.sampled,``checks.sampleLink,``checks.measured,``Framework.Automatic.Observation.constant,
     ``Framework.Automatic.Complete.verified,``Header.Linked.function]
  let activation := [``checks.selectmax,``RefEffect,``Framework.Activation.enter,
    ``Framework.Activation.Body.call,``Framework.Activation.Body.branch,
    ``Framework.Activation.Body.ret,``Framework.Activation.Body.bracedRet,
    ``Framework.Activation.Cleaning.done,``Framework.Activation.Supply.cons,
    ``Framework.Activation.Retire.cons,``Framework.CallLocal.effect,``Action.frame,``end_point]
  for claim in [``checks.adjustOpen,``checks.adjustPaused] do
    audit "opaque nested return" [claim] (``Framework.Write.spec :: ``checks.adjustChecked :: banned) activation
  audit "linked nested return" [``checks.adjustChecked] banned
    (``checks.adjustOpen :: ``Framework.Write.spec :: ``Framework.WriteBody.preinc :: activation)
  audit "live initializer and pending destructor" [``checks.stampPrefix] banned
    [``checks.stamped, ``Framework.Construction.execute, ``Framework.Construction.field,
     ``Exec.intField, ``To.register]
  let rule := [``Framework.Output.prove, ``Framework.OutputBody.assign, ``Framework.Returning.invoke,
    ``Framework.ReceiverField.read, ``Framework.ReceiverField.inside,
    ``Framework.Projected.read, ``Framework.Read.member, ``Framework.Read.variable,
    ``Header.Linked.function, ``Header.Linked.record, ``Indexed.Certified.lift, ``Indexed.write]
  audit "addition" [``checks.addDelta] banned (``checks.stamp :: ``Framework.Read.add :: rule)
  audit "subtraction" [``checks.difference] banned
    (``checks.offset :: ``Framework.Read.sub :: ``Framework.Read.mul :: rule)
  let both := [``Framework.Order.main, ``Framework.Order.wp_owned, ``Framework.Order.wp_args,
    ``Framework.Order.wp_call, ``Framework.Order.Calculate.prove, ``Framework.Order.Arg.postInc,
    ``write_point, ``agreement, ``wp, ``wp_call_orders]
  audit "open pair" [``checks.decimal, ``checks.octal] (`Theseus.Library :: banned)
    [``Framework.Order.Calculate.prove, ``checks.orderpost, ``checks.orderset]
  audit "two increments" [``checks.post_checked] (`Theseus.Library :: banned) (``checks.orderpost :: both)
  audit "assignment and increment" [``checks.set_checked] (`Theseus.Library :: banned)
    (``checks.orderset :: ``Framework.Order.Arg.assign :: both)
  for witness in [``checks.post_lr, ``checks.post_rl, ``checks.set_lr, ``checks.set_rl] do
    audit "order witness" [witness] [``VerifiedMain,``Segment,``wp] [``explore_sound,``OutcomeOf]
  audit "wrong increment order" [``checks.post_reject] [``checks.post_checked]
    [``checks.post_rl, ``VerifiedMain.only]
  audit "wrong assignment order" [``checks.set_reject] [``checks.set_checked]
    [``checks.set_lr, ``VerifiedMain.only]

  let cursorRules := [``checks.pointerheader,``Header.Linked.function,``Framework.MethodBody.enter]
  audit "Nonowning direct calls" [``checks.readCursor,``checks.goCursor] banned
    (``Framework.MethodBody.returnField :: ``Framework.MethodBody.writeField :: cursorRules)
  audit "Follow through observer" [``checks.followCursor] banned
    (``Framework.InMethod.compareRoots :: ``Framework.Nested.unary :: ``Framework.Nested.call ::
      ``checks.readCursor :: ``checks.goCursor :: cursorRules)
  audit "Publish cursor" [``checks.publishCursor] banned
    [``checks.pointerheader,``Framework.Destination.pointerInput,``Framework.Destination.Reserved.install,
     ``Header.Linked.record,``Framework.Destination.build]
  audit "Dispose array member" [``checks.dropSamples] banned
    [``checks.pointerheader,``Framework.ScalarMember.finalizer,``Framework.MethodBody.delete,``Framework.Disposable.eval]

namespace checks
#print axioms sampled
#print axioms sampleLink
#print axioms measured
#print axioms sampleVerified
#print axioms sliceLinked
#print axioms allocateSlice
#print axioms readCursor
#print axioms goCursor
#print axioms followCursor
#print axioms publishCursor
#print axioms dropSamples
#print axioms adjustOpen
#print axioms nested
#print axioms adjustPaused
#print axioms adjustChecked
#print axioms stampPrefix
#print axioms addDelta
#print axioms difference
#print axioms decimal
#print axioms octal
#print axioms post_checked
#print axioms set_checked
#print axioms post_lr
#print axioms post_rl
#print axioms set_lr
#print axioms set_rl
#print axioms post_reject
#print axioms set_reject
end checks
