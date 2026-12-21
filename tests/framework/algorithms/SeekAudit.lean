import SeekControls
import SeekIndices
import tests.framework.AuditModules

namespace Theseus.Tests.SeekSchema.Audit
open Lean Framework Applications.Seek Library.Search

#print axioms success
#print axioms realize
#print axioms contract
#print axioms position
#print axioms record
#print axioms runs
#print axioms operations
#print axioms access
#print axioms Controls.terminal
#print axioms Controls.noExtra
#print axioms Controls.fieldChanged
#print axioms Controls.comparisonChanged

set_option maxHeartbeats 8000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let banned := [`Theseus.Applications.Seek.implementationAt,
    `Theseus.Applications.Seek.implementation,`Theseus.Library.Search.implementation,
    `Theseus.Tests.SeekSchema.Controls]
  checkPass env [``contract] banned [``success,``selectedAt,``expand,``atPath,
    ``Algorithm.Checked.link,``recover,``realize,``genericAt,``Raw.dispatch,``Objects.dispatch,
    ``Operations.traverse,``Operations.inspect,``Operations.stop]
  checkPass env [``access] banned [``Algorithm.Checked.atHole,``Algorithm.Checked.applyAt,
    ``position,``runs,``Raw.dictionary,``Objects.dictionary,``checkedRead]
  checkModules env [`Theseus.Framework.Algorithm,`SeekSchema,`SeekRuns,`SeekInstances,
      `SeekControls] [] [``record,``Controls.outcomes,``Controls.resultChanged,
      ``Controls.fieldChanged,``Controls.missingOperand,``Controls.changedDispatch]

end Theseus.Tests.SeekSchema.Audit
