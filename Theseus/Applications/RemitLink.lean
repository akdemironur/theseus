import Theseus.Applications.Remit
import Theseus.Applications.Credit
import Theseus.Library.Bonus.PaymentAlt
import Theseus.Applications.Owner

namespace Theseus.Applications.Settlement
open Logic Library Library.Unique Library.Bonus Framework Framework.Automatic

def alternate := cpp_select% (select paymentAlt_declarations (.free "bonus"))

theorem owners : Header.Linked library payment := by
  constructor <;> first | rfl | decide

theorem alternateOwners : Header.Linked library paymentAlt := by
  constructor <;> first | rfl | decide

theorem first : Complete payment 36 :=
  pay rfl (Owner.implementation owners) (Credit.single award rfl)

theorem second : Complete paymentAlt 36 :=
  pay rfl (Owner.implementation alternateOwners) (Credit.summed alternate rfl)

theorem verified : VerifiedMain payment (· = 36) (fun _ => False) := first.verified

theorem verifiedAlt : VerifiedMain paymentAlt (· = 36) (fun _ => False) := second.verified

end Theseus.Applications.Settlement
