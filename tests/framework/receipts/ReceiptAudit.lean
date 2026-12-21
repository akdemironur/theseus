import ReceiptControls
import ReceiptExport
import tests.framework.AuditParts

namespace ReceiptCases.Audit
open Lean Theseus.Tests Theseus.Framework Theseus.Framework.Revalidate

#print axioms Plan.Checked.exchange
#print axioms Plan.Checked.fromTape
#print axioms Plan.Loaded.unique

set_option maxHeartbeats 9000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let common := [``Plan.Checked.exchange,``Plan.Checked.reopen,``Plan.Checked.revalidate,
    ``Plan.Loaded.current,``Plan.coverage,``Plan.resolve,``Plan.capture,``Plan.readBack]
  let exclude := [``Count.Replay.parent,``OwnerReset.Replay.parent,``File.parse,``File.propose,
    ``Plan.encode,``ReceiptCases.proposal,``ReceiptCases.dataA,``ReceiptCases.dataB]
  checkPass env [``Count.Replay.exchanged] ([``Pair.editB,``Count.Counter.increment] ++ exclude)
    (common ++ [``Count.Replay.external,``Count.Replay.accepted,``Count.Cursor.advance,
      ``Count.Counter.assign,``Count.Readable.compare,``Pair.a,``Pair.editA])
  checkPass env [``OwnerReset.Replay.exchanged] ([``Pair.editA,``OwnerReset.Replace.dropOld] ++ exclude)
    (common ++ [``OwnerReset.Replay.external,``OwnerReset.Replay.accepted,``OwnerReset.Nested.body,
      ``OwnerReset.Nested.enter,``OwnerReset.Replace.capture,``OwnerReset.Replace.dropSaved,
      ``OwnerReset.Replace.liftReplacement,``Pair.b,``Pair.editB])
  checkPass env [``Observers.retainedA,``Observers.retainedB]
    ([``Count.Replay.exchanged,``OwnerReset.Replay.exchanged] ++ exclude)
    [``Observers.lift,``Observers.Selected.observe,``Observers.loadA,``Observers.loadB]
  checkPass env [``Plan.Matches,``Plan.capture,``Plan.readBack,``Plan.Accepted]
    [``Plan.resolve,``Policy.choose,``Plan.encode] [``Binding.read,``focus,``Plan.Loaded]
  checkParts env [`Theseus.Framework.Receipt,`Theseus.Framework.ReceiptFile,`ReceiptProfiles,
    `ReceiptCount,`ReceiptReset,`ReceiptControls,`ReceiptExport] []
    [``swapped,``staleBindings,``unknown,``trailing,``foreign,``wrongVersion,``missing]

end ReceiptCases.Audit
