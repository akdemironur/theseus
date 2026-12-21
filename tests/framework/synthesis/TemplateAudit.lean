import TemplateStride
import TemplateSeries
import TemplateErase
import TemplateScan
import TemplateReverse
import TemplateChecksum
import PropagationControls
import InvariantSeries
import InvariantList
import tests.framework.AuditModules

/-! Compare endpoints using their types. The original complete proofs are
    deliberately unavailable to every new proof through the dependency gate. -/
namespace Theseus.Tests.Templates
open Lean Framework.Propagation PropagationCases

private def typeOf (env : Environment) (n : Name) : CoreM Lean.Expr := do
  let some (.thmInfo info) := env.checked.get.find? n | throwError "expected theorem {n}"
  pure info.type

/-- Only a nondependent method or facts argument can be removed. Preserve all
    physical parameters and hypotheses in their original order. -/
private def dropOne (kind : Name) : Lean.Expr → CoreM Lean.Expr
  | .forallE n ty b bi => do
    if ty.isAppOf kind then
      if b.hasLooseBVar 0 then throwError "result depends on {kind}"
      return b.lowerLooseBVars 1 1
    return .forallE n ty (← dropOne kind b) bi
  | _ => throwError "missing comparison parameter {kind}"

private def compare (env : Environment) (a b : Name)
    (left right : Lean.Expr) : CoreM Unit := do
  unless Kernel.isDefEqGuarded env {} left right do throwError "mismatch between {a} and {b}"

/-- Two older explicit statements introduce independent implicit parameters
    in a different order. Permute this prefix without dropping a binder. -/
private def reorder (type : Lean.Expr) (order : List Nat) : CoreM Lean.Expr :=
  Meta.MetaM.run' do
    unless order.mergeSort == List.range order.length do throwError "expected a permutation"
    Meta.forallBoundedTelescope type (some order.length) fun xs rest => do
      unless xs.size == order.length do throwError "missing parameters"
      for x in xs do
        unless (← x.fvarId!.getDecl).binderInfo.isImplicit do throwError "expected implicit parameter"
      let result ← Meta.mkForallFVars (order.toArray.map (xs[·]!)) rest
      discard <| Meta.check result
      return result

private def dispatch (env : Environment) (root common site : Name) (automatic : Bool) :
    CoreM Unit := do
  let some (.thmInfo info) := env.checked.get.find? root | throwError "missing {root}"
  let body := if automatic then
      mkLambda `mode .default (mkConst ``Method) <|
        mkApp (mkConst common) (mkApp2 (mkConst ``inferred) (mkConst site) (mkBVar 0))
    else mkApp (mkConst common) (mkApp (mkConst ``direct) (mkConst site))
  let value := match automatic,info.value with
    | true,.lam n ty b bi => Lean.Expr.lam n ty b.eta bi
    | _,v => v.eta
  unless value == body do throwError "unexpected dispatch at {root}"

set_option maxHeartbeats 12000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let old := [`Theseus.Tests.PropagationControls,`Theseus.Tests.InvariantSeries,
    `Theseus.Tests.InvariantList,``RecurrenceSeries.traverse,``RecurrenceSeries.call,
    ``RecurrenceSeries.invocation,``RecurrenceChecksum.traverse,``RecurrenceChecksum.call,
    ``RecurrenceChecksum.invocation,``RecurrenceChecksum.run,
    ``Applications.Nodes.stableTurn,``Applications.Nodes.reversePath,
    `Theseus.Library.IntList.reverse_loop,``AuxiliaryReverse.operation,
    `WhileSearch.scan,`Erase.clearAll,``PropagationStride.traverse,``PropagationStride.rule,
    `Theseus.Tests.PropagationScan,`Theseus.Tests.PropagationErase,`Theseus.Tests.PropagationSeries,
    `Theseus.Tests.PropagationChecksum,`Theseus.Tests.PropagationReverse]
  let engine := [``inferred,``infer,``proposal,``PropagationCases.checked,``success,``accepted,
    ``Verified.init,``Verified.step,``Verified.read]
  let targets := [
    (``Loop.stride,``Stride.template,``Stride.automatic,``Stride.rule,``PropagationStride.rule,
      [``Stride.loop,``PropagationStride.add,``Facts.stop]),
    (``Loop.series,``Series.template,``Series.automatic,``Series.invocation,``RecurrenceSeries.invocation,
      [``Series.call,``Series.traverse,``Series.advance,``RecurrenceSeries.body,``Facts.stop]),
    (``Loop.erase,``Erase.template,``Erase.automatic,``Erase.clear,``PropagationErase.clear,
      [``_root_.Erase.oneMore,``Erase.advance]),
    (``Loop.scan,``Scan.template,``Scan.automatic,``Scan.scan,``PropagationScan.scan,
      [``Scan.ready,``Scan.advance,``Scan.terminal]),
    (``Loop.reverse,``Reverse.template,``Reverse.automatic,``Reverse.operation,``PropagationReverse.operation,
      [``Reverse.executeTurn,``Reverse.advance,``AuxiliaryCases.generated,``Library.IntList.reverse_step]),
    (``Loop.checksum,``Checksum.template,``Checksum.automatic,``Checksum.invocation,``RecurrenceChecksum.invocation,
      [``Checksum.call,``Checksum.traverse,``Checksum.retirement,``Checksum.advance,``RecurrenceChecksum.body])]
  for (site,fixed,auto,common,reference,localSteps) in targets do
    let original ← typeOf env reference
    let goal ← if [``Loop.series,``Loop.checksum].contains site then pure original
      else dropOne ``Method original
    compare env fixed reference (← typeOf env fixed) goal
    compare env auto reference (← dropOne ``Method (← typeOf env auto)) goal
    dispatch env fixed common site false
    dispatch env auto common site true
    let need := [common,``Facts.init,``Facts.step] ++ localSteps
    checkPass env [fixed] (``same :: old ++ engine) (need ++ [``direct,``Basis.start,``Basis.move])
    checkPass env [auto] (``same :: ``direct :: old) (need ++ engine)
  for (current,reference) in [(``Series.traverse,``PropagationSeries.traverse),
      (``Checksum.traverse,``PropagationChecksum.traverse)] do
    compare env current reference (← dropOne ``Facts (← typeOf env current))
      (← dropOne ``Method (← typeOf env reference))
  -- Existing arithmetic/shape deletion, handwritten controls and the
  -- standalone auxiliary-lemma client enter this comparison by type only.
  for (current,reference,order) in [(``Series.template,``InvariantSeries.invocation,[]),
      (``Checksum.template,``InvariantList.invocation,[0,2,1]),
      (``Erase.template,``_root_.Erase.clearAll,[]),
      (``Scan.template,``WhileSearch.scan,[0,5,2,1,3,4]),
      (``Reverse.template,``AuxiliaryReverse.operation,[])] do
    compare env current reference (← typeOf env current)
      (← reorder (← typeOf env reference) order)
  checkModules env [`TemplateFacts,`TemplateStride,`TemplateSeries,`TemplateErase,`TemplateScan,
    `TemplateReverse,`TemplateChecksum] old [``same,``overstep,``badPayment]

end Theseus.Tests.Templates
