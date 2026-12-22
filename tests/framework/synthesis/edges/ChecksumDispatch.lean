import ChecksumBridge
import tests.framework.pure.DispatchChecksum

namespace Theseus.Tests.ChecksumBridge.Dispatch
open Framework Templates

theorem step : Updates :=
  fun {u k slots m} => @DispatchChecksum.executed k u slots m

theorem fixed : Checksum.Goal := bridge (@step) (direct .checksum)

theorem generated (mode : Propagation.Method) : Checksum.Goal :=
  bridge (@step) (inferred .checksum mode)

end Theseus.Tests.ChecksumBridge.Dispatch
