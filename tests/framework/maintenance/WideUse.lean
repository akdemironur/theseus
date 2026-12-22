import WideBoundary
import WideParent
import tests.framework.AuditModules

/-! Uniform consumer for the two public layout edits. The first local
    belongs to the null arm. Only the saved variant introduces another. -/
namespace OwnerReset.Wide.Now
open Lean Theseus Theseus.Library Theseus.Tests

theorem useCurrent (a : Args) (sup : inputs a) :
    (∀ (t : Unique.Site), t.root = a.s.root → ∀ r, ¬OwnerDestroy.Supports a.m t r) ∧
    Client.RoundTrip a Pair.invB getter.key none 8 (Replay.word a.m) ∧
    ∀ j n, Unique.Target a.m (some j) → a.m.blocks[0]? = some none →
      Client.RoundTrip a Pair.invB getter.key (some (j,n)) (1 + wanted.locals.length) [] :=
  rebind (pay := 1 + wanted.locals.length) parent observe a sup

#print axioms useCurrent

set_option maxHeartbeats 30000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  checkPass env [``useCurrent] [``Replay.parent,``Client.both,``Pair.editB]
    [``parent,``observe,``rebind,``Supports.incompatible,``Client.use,``Pair.invB,
     ``Checked.nullArm,``Checked.path,``tagPreserved]
end OwnerReset.Wide.Now
