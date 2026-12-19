import Theseus.Framework.Disposal
namespace Theseus.Framework
open Logic Logic.Indexed Library.Method

namespace MethodBody

variable {p : Program} {d : Definition p} {m out : Memory} {i j k l r : Info}
  {a x addr : Addr} {cls key id : String} {arg : Arg} {ptr : PrivatePointer}
  {ss : List Stmt} {v w z : Value} {cost : Nat} {e : Expr}
  {t : Ty} {b c : Block} {g : Nat}

theorem returnField (slot : MemberSlot m a addr cls key b c g t w)
    (valid : arg.distinct) (ok : w ≠ .uninit) (result : w = v) :
    MethodBody d cls a arg .none [.ret (some (.cast r "LValueToRValue" (.member i (.unary j "*" false
      (.cast k "LValueToRValue" (.var l "this"))) key)))] m m v arg.cost :=
  result ▸ ret (slot.read (localPtr := .none) valid trivial ok)

theorem writeField (slot : MemberSlot m a addr cls key b c g t w)
    (valid : arg.distinct) (free : ptr.free)
    (rhs : Eval p e (ptr.memory (frame cls a arg m)) z (ptr.memory (frame cls a arg m)))
    (tail : MethodBody d cls a arg ptr ss (put m addr c z) out v cost) :
    MethodBody d cls a arg ptr (.eval (.binary r "=" (.member i (.unary j "*" false
      (.cast k "LValueToRValue" (.var l "this"))) key) e) :: ss) m out v cost :=
  step (next := ptr) (slot.write valid free rhs) tail

theorem nullValue {n : Int}
    (convert : castValue m i.ty "NullToPointer" (literal j n) = .ok (.ptr .null)) :
    Eval p (.cast i "NullToPointer" (.lit j n)) m (.ptr .null) m :=
  Eval.cast Eval.lit (by decide) convert

theorem inputPointer (runtime : m.constantFloor = none) :
    Eval p (.cast i "LValueToRValue" (.var j id))
      (body cls a (.pointer id x) m) (.ptr x) (body cls a (.pointer id x) m) :=
  Library.Method.pointer runtime

end MethodBody
end Theseus.Framework
