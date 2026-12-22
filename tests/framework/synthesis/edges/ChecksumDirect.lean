import ChecksumBridge

namespace Theseus.Tests.ChecksumBridge.Direct
open Framework Templates

theorem step : Updates := @RecurrenceCases.checksumStep

theorem fixed : Checksum.Goal := bridge (@step) (direct .checksum)

theorem generated (mode : Propagation.Method) : Checksum.Goal :=
  bridge (@step) (inferred .checksum mode)

end Theseus.Tests.ChecksumBridge.Direct
