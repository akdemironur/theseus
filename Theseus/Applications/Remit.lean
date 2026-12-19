import Theseus.Applications.OwnerRegistration
import Theseus.Framework.Automatic.Observation
import Theseus.Library.Bonus.Payment

namespace Theseus.Applications.Settlement
open Library Library.Unique Library.Bonus Framework Framework.Automatic

def award := cpp_select% (select payment_declarations (.free "bonus"))

theorem pay {p : Program} {V : View} (entry : Entry p (statements payment))
    (owners : Spec p V) (credit : Observation p award.key 5) : Complete p 36 := by
  cpp_client

end Theseus.Applications.Settlement
