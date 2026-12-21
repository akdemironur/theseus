import SeekRuns
import Theseus.Applications.Seek.SelectedAt

namespace Theseus.Tests.SeekSchema
open Library.Search

#eval [Selection.int2,.int4,.uint2,.uint4].map fun c =>
  [Mode.raw,.object].map fun mode => library.funcs.findIdx (·.name == c.template.fn mode)

end Theseus.Tests.SeekSchema
