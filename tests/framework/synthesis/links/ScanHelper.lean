import ScanHistory
import Theseus.Framework.AuxiliaryMode

namespace Theseus.Tests.Skipped

theorem generated : Restore := by
  intro xs
  fail_if_success cpp_aux_lookup
  cpp_aux

#print axioms generated

end Theseus.Tests.Skipped
