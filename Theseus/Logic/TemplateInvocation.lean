import Theseus.Logic.Invocation

/-! A resolved function template specialization calls its selected
body. The arguments may be references. Both evaluation orders of the
two pure operands are admitted. -/
noncomputable section
namespace Theseus.Logic.Indexed
open Iris Iris.BI
local bi (IProp CppGF)

variable {γ : GName} {p : Program} {name : String} {m : Memory}
  {P : Assertion} {k : Code} {vs : Stack} {Q : Ensures}
  {i : Info} {a b : Expr} {x y : Value}

theorem Invocation.template2 (invoke : Invocation γ p name [x,y] m P k vs Q)
    (left : Eval p a m x m) (right : Eval p b m y m) :
    Rule γ p (.live (.eval (.specialization i name [a,b]) :: k) vs m) m P k vs Q := by
  have dispatch : To p (.live (.eval (.specialization i name [a,b]) :: k) vs m)
      (.live (.eval (.call i name [a,b]) :: k) vs m) := Segment.one rfl rfl
  intro hist post frame next
  apply dispatch.wp
  apply wp_call2 left right
  intro order stack hd
  exact invoke i order stack hd hist post frame next

end Theseus.Logic.Indexed
