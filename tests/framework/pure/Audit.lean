import tests.framework.KernelDeps
import tests.framework.pure.Native
import tests.framework.pure.Certified
import tests.framework.pure.Proposals
import tests.framework.pure.Controls

/-!
Focused comparison on the two integral calls and two queue expression
sites. Replay in dependency order with the project toolchain and -R .
from the project root. Place private outputs at their module-relative
paths. The first arm imports Sites then Native. The independent arm
requires Sites, Theseus.Framework.Pure, Replay, Certified and Controls.
Only after that compile Theseus.Framework.PureHints and Proposals, then
tests.framework.KernelDeps and this file. Replaying a proof never runs the
proposal search. The source bodies remain symbolic in all caller inputs.

The seven traces discharge two queue inequalities, both sides of the
signed 64-bit step, both branches of the next-code narrowing and the
unsigned subtraction. Local coercions, range conversions and truth
testing still use explicit proofs. QueueVC stops at the arithmetic and
Eval sites in the linked methods. It does not replace the queue lifetime
or body proof. The actual reference and projection judgments close here.

These are development arms, with no speed or adoption claim. Traverse
checked declarations including opaque values and instance arguments.
This module is downstream from both independent proof arms. -/
namespace Theseus.Tests.PureSites
open Lean Framework Framework.Pure Library.Integral

#print axioms Linear.replay
#print axioms Modular.replay
#print axioms Native.referenceSpec
#print axioms Native.methodSpec
#print axioms Native.queueSpec
#print axioms Certified.referenceSpec
#print axioms Certified.methodSpec
#print axioms Certified.queueSpec

set_option maxHeartbeats 6000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let never := [`Theseus.Applications,`Theseus.Library.Circular.Represents.push_arithmetic,
    `Theseus.Library.Circular.Represents.pop_arithmetic,`Theseus.Library.Queue.Inside.tail,
    `Theseus.Library.Queue.Inside.nextHead,`Theseus.Framework.Pure.Hints]
  checkPass env [``Native.referenceSpec,``Native.methodSpec,``Native.queueSpec]
    (never ++ [`Theseus.Tests.PureSites.Certified,`Theseus.Tests.PureSites.Trace,
      `Theseus.Framework.Pure])
    [``Native.advance,``Native.adjust,``Native.bound,``referenceLink,``methodLink,``queue]
  let forbidden := `Theseus.Tests.PureSites.Native :: never
  checkPass env [``Certified.referenceSpec] forbidden
    [``referenceLink,``incrementProgram,``Certified.advance,``Trace.next,``Trace.regular,
     ``Trace.wrap,``Modular.replay,``Integral.Reader.binary,``Integral.Width.prove,``Write.spec]
  checkPass env [``Certified.methodSpec] forbidden
    [``methodLink,``adjustmentProgram,``Certified.adjust,``Trace.offset,``Trace.stepSafe,
     ``Trace.subtract,``Trace.minProof,``Trace.maxProof,``Linear.replay,``Modular.replay,
     ``Integral.Reader.binary,``Integral.Reader.truth,``Output.prove]
  checkPass env [``Certified.queueSpec] forbidden
    [``queue,``indexVC,``tail,``nextHead,``Trace.queueBound,``Trace.signedProof,
     ``Trace.turnProof,``Linear.replay,``Library.Queue.Source.push_def,``Library.Queue.Source.pop_def]
  checkPass env [``Hints.linear,``Hints.modular]
    [`Theseus.Tests.PureSites] [``Linear.check,``Modular.check]

-- A same-type replacement through a hidden implementation, then through
-- an inferred instance. Verify that each negative check fails at precisely
-- the requested declaration, rather than for an incidental reason.
namespace Reject
class Arithmetic where
  proof : Bound

opaque forwarded : Bound := Native.bound
local instance wrong : Arithmetic := ⟨forwarded⟩
theorem inferred [Arithmetic] : Bound := Arithmetic.proof
theorem replaced : Bound := inferred

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  for forbidden in [``Native.bound,``wrong] do
    let rejected ← try
      checkPass env [``replaced] [forbidden] []
      pure false
    catch ex =>
      let msg ← ex.toMessageData.toString
      unless msg.contains s!"depends on forbidden {forbidden}" do
        throw ex
      pure true
    unless rejected do throwError "accepted prohibited arithmetic dependency {forbidden}"

end Reject
end Theseus.Tests.PureSites
