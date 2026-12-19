import Theseus.Applications.Seek.Selected
import Theseus.Applications.Seek.Body

namespace Theseus.Applications.Seek
open Library.Search

theorem implementation {p : Program} (link : Header.Linked library p) (c : Selection) :
    Spec p c.template := generic (instantiated link c) c.layout

end Theseus.Applications.Seek
