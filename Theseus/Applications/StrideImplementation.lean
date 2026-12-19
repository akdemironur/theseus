import Theseus.Applications.StrideContract
import Theseus.Applications.StrideHeader

namespace Theseus.Applications.Stride
open Framework

theorem implementation {p : Program} (link : Header.Linked library p) :
    Operation p "stride" effect := by
  cpp_verify using link

end Theseus.Applications.Stride
