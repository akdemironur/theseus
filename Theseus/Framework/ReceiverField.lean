import Theseus.Library.Direct
import Theseus.Logic.StableRules

/-! Projection and updates of a field through the actual implicit object
parameter. Source IDs and expression information come from the statement.
The receiver and cell may have different storage durations. -/
namespace Theseus.Framework

open Logic Logic.Indexed Library.Method

structure ReceiverField (m : Memory) (root slot : Addr) (id : String) : Prop where
  receiver : ∃ d, m.lookup "this" = .ok (.loc d) ∧ m.load (.loc d) = .ok (.ptr root)
  object : m.designate (.ptr root) = .ok (.loc root)
  field : m.member (.loc root) id = .ok (.loc slot)

namespace ReceiverField
variable {m : Memory} {a d : Addr} {id cls : String} {p : Program} {h c b : Block}
  {arg : Arg} {member : Theseus.Member} {g : Nat} {ty : Ty} {v z : Value}
  {i j k l r : Info} {e : Expr}

theorem ofDirect (h : Direct m a b cls)
    (found : b.fields.find? (·.id == id) = some member) (binding : member.binding = some d)
    (receiver : ∃ x, m.lookup "this" = .ok (.loc x) ∧ m.load (.loc x) = .ok (.ptr a)) :
    ReceiverField m a d id :=
  ⟨receiver,h.designate,h.member found binding⟩

theorem inside (h : Direct m a b cls)
    (found : b.fields.find? (·.id == id) = some member) (binding : member.binding = some d)
    (valid : arg.distinct) :
    ReceiverField (body cls a arg m) a d id := by
  have bound := (Array.getElem?_eq_some_iff.mp h.present).choose
  exact ofDirect h.inside found binding (Library.Method.receiver valid (by omega))

theorem stableSelf (h : ReceiverField m a d id) :
    Stable.Eval p (.unary i "*" false (.cast j "LValueToRValue" (.var k "this"))) m (.loc a) m := by
  obtain ⟨_,name,read⟩ := h.receiver
  exact Stable.Eval.dereference (Stable.Eval.cast (Stable.Eval.var name) (by decide) read) h.object

theorem stableProject (h : ReceiverField m a d id) :
    Stable.Eval p (.member i (.unary j "*" false
      (.cast k "LValueToRValue" (.var l "this"))) id) m (.loc d) m :=
  Stable.Eval.member h.stableSelf h.field

theorem stableRead (h : ReceiverField m a d id) (cell : Slot m d c g ty .live v)
    (readable : v ≠ .uninit) :
    Stable.Eval p (.cast r "LValueToRValue" (.member i (.unary j "*" false
      (.cast k "LValueToRValue" (.var l "this"))) id)) m v m :=
  Stable.eval_read h.stableProject cell readable

theorem stableWrite (h : ReceiverField m a d id) (cell : Slot m d c g ty .live v)
    (rhs : Stable.Eval p e m z m) :
    Stable.Exec p (.eval (.binary r "=" (.member i (.unary j "*" false
      (.cast k "LValueToRValue" (.var l "this"))) id) e)) m (put m d c z) :=
  Stable.Exec.discard (Stable.eval_assign rhs h.stableProject cell)

theorem project (h : ReceiverField m a d id) :
    Eval p (.member i (.unary j "*" false
      (.cast k "LValueToRValue" (.var l "this"))) id) m (.loc d) m :=
  h.stableProject.plain

theorem read (h : ReceiverField m a d id) (cell : Slot m d c g ty .live v)
    (readable : v ≠ .uninit) :
    Eval p (.cast r "LValueToRValue" (.member i (.unary j "*" false
      (.cast k "LValueToRValue" (.var l "this"))) id)) m v m :=
  (h.stableRead cell readable).plain

theorem write (h : ReceiverField m a d id) (cell : Slot m d c g ty .live v)
    (rhs : Eval p e m z m) :
    Exec p (.eval (.binary r "=" (.member i (.unary j "*" false
      (.cast k "LValueToRValue" (.var l "this"))) id) e)) m (put m d c z) :=
  Exec.discard (eval_assign rhs h.project cell)

end ReceiverField
end Theseus.Framework
