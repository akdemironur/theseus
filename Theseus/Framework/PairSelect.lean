import Theseus.Framework.PairTransfer
import Theseus.Framework.Projection

namespace Theseus.Framework.Pair

/-- Project two initializer sites and argument names. Selected.ofLink
    checks the whole function and layout against the resulting schema. -/
def describe {p : Program} (d : Definition p) : Part.Query Schema :=
  match d.fn.params, d.fn.body with
  | [⟨_,.ptr (.record cls),_⟩,a,b], .seq [
      .fieldInit x (.cast i _ (.var j _)),
      .fieldInit ⟨last,.ptr ty,_⟩ (.cast k _ (.var l _)),_] =>
      .ok ⟨cls,d.key,ty,x.id,last,a.id,b.id,i,j,k,l⟩
  | _,_ => .error [d.key,statementSite d.fn.body,"expected int and pointer initializers"]

end Theseus.Framework.Pair
