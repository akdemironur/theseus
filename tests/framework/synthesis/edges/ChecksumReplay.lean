import ChecksumBridge
import tests.framework.pure.ChecksumCertificate

namespace Theseus.Tests.ChecksumBridge.Replay
open Framework Templates

/-- The paired certificate uses the same implicit local inputs in a different
order. No arithmetic or physical hypothesis is discharged by the bridge. -/
theorem step : Updates :=
  fun {u k slots m} => @ChecksumCertificate.executed k u slots m

theorem fixed : Checksum.Goal := bridge (@step) (direct .checksum)

theorem generated (mode : Propagation.Method) : Checksum.Goal :=
  bridge (@step) (inferred .checksum mode)

end Theseus.Tests.ChecksumBridge.Replay
