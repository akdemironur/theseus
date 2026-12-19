import Theseus.Applications.OwnerModel
import Theseus.Framework.FieldMode

namespace Theseus.Applications.Owner
open Logic Logic.Indexed Library Library.Unique Framework

variable {p : Program} {s : Site} {q r : Point}

theorem query (link : Header.Linked library p) (h : Ready m s q) :
    FieldEffect p getName s.loc [] m m (ptr q) 1 := by
  rw [addressValue]
  cpp_fields link [pointer h]

theorem release (link : Header.Linked library p) (h : Ready m s q) :
    FieldEffect p releaseName s.loc [] m (update m s q none) (ptr q) 2 := by
  rw [addressValue]
  cpp_fields link [pointer h]

theorem replace (link : Header.Linked library p) (h : Ready m s q) (r : Point) :
    FieldEffect p resetName s.loc [ptr r] m (update (dropped m q) s q r) .unit 2 := by
  unfold update
  rw [addressValue]
  cpp_fields link [pointer h, validTarget h.target, stale h]

end Theseus.Applications.Owner
