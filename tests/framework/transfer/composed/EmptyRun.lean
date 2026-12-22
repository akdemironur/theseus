import RecurrenceSource
import NormalWalk

namespace PublicCalls.Empty
open Theseus Theseus.RollbackTrace Theseus.Tests.RecurrenceSource

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem walk : Walk program .all (initial program) [] (.final (.normal 0)) :=
  record_sound (fuel := 512) (Witness.extract (by decide +kernel))

#print axioms walk
end PublicCalls.Empty
