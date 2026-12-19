import Theseus.Applications.Seek.SelectedAt
import Theseus.Applications.Seek.Body

namespace Theseus.Applications.Seek
open Library.Search

theorem implementationAt {p : Program} (link : Header.Linked library p) (c : Selection) :
    Spec p c.template :=
  @genericAt (locations c) _ _ _ (instantiatedAt link c) c.layout

end Theseus.Applications.Seek
