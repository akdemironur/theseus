import tests.framework.KernelDeps
import tests.framework.pure.SaturateDirected
import tests.framework.pure.SaturateReplay
import tests.framework.pure.SaturateControls
import tests.framework.pure.SaturateProposals

/-!
Compare the two complete local judgments in SaturateSites. Neither arm
may import its answer through the existing specialized lemma. The graph
is optional. Run SaturateReplay without SaturateGraph and test saturation
only downstream. The direct paths use three explicit arithmetic rewrites
and two list rewrites. The extracted paths use eight and seven nodes
respectively, including congruence and transitivity. These development
counts do not establish a timing advantage or change the default.
-/
namespace Theseus.Tests.Islands
open Lean Framework.Saturate Library

#print axioms Proof.replay
#print axioms Directed.pop
#print axioms Directed.reverse
#print axioms Replay.pop
#print axioms Replay.reverse
#print axioms Replay.offsetEdges
#print axioms Replay.sequenceEdges

set_option maxHeartbeats 6000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let blocked := [`Theseus.Applications,``IntList.reverse_progress,``IntList.Turn.ready,
    ``Circular.slot_advance,``Circular.Represents.advance,`Theseus.Framework.Saturate.Graph]
  let circular := [``Pop.checked,``Pop.index,``PureSites.nextHead,``Fin.cast,``Queue.Source.pop_def]
  let reversal := [``Reverse.checked,``Reverse.stitchReady,``IntList.reverse_step,
    ``IntList.Source.reverse_def,``IntList.Turn.step,``IntList.Turn.finish,``List.reverse_perm]
  checkPass env [``Directed.pop,``Directed.reverse]
    (blocked ++ [`Theseus.Tests.Islands.Replay,`Theseus.Framework.Saturate])
    (circular ++ reversal ++ [``Directed.advance,``Directed.progress])
  let excluded := `Theseus.Tests.Islands.Directed :: blocked
  checkPass env [``Replay.pop] excluded
    (circular ++ [``Replay.advance,``Replay.headPath,``Proof.replay,``rootSound])
  checkPass env [``Replay.reverse] excluded
    (reversal ++ [``Replay.progress,``Replay.turnPath,``Proof.replay,``rootSound])
  checkPass env [``Replay.offsetEdges,``Replay.sequenceEdges]
    [`Theseus.Tests.Islands.Directed,``Replay.pop,``Replay.reverse]
    [``Graph.propose,``Graph.saturate,``Graph.merge,``Graph.Graph.checked,``Graph.Graph.sound,``Proof.check]

end Theseus.Tests.Islands
