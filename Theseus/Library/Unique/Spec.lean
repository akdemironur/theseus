import Theseus.Library.Unique.Leave
import Theseus.Library.Unique.Move

namespace Theseus.Library.Unique

structure Spec (p : Program) (V : View) : Prop where
  empty : Empty p V
  adopt : Adopt p V
  move : Move p V
  get : Get p V
  release : Release p V
  reset : Reset p V
  assign : Assign p V
  self : SelfAssign p V
  destroy : Destroy p V

end Theseus.Library.Unique
