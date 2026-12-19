import Theseus.Framework.FieldEffect
import Theseus.Framework.MethodBlock

namespace Transfer.Pointer
open Theseus Theseus.Framework Theseus.Logic Theseus.Library.Method

variable {p : Program} {m : Memory} {a d : Addr} {cls key : String} {b c : Block}
  {g : Nat} {t : Ty} {q : Option Nat}

theorem valid (release : Disposable m false .int 1 q) :
    NullTest (baseAddress q) q.isNone := by
  cases q with
  | none => exact ⟨rfl,rfl,rfl⟩
  | some j =>
    obtain ⟨_,grant,_⟩ := release j rfl
    simp [NullTest, baseAddress, grant.nz]

theorem observe (equal : Bool) (f : Definition p)
    (slot : MemberSlot m a d cls key b c g t (.ptr (baseAddress q)))
    (active : b.phase = .live)
    (release : Disposable m false .int 1 q) (guard : m.blocks[0]? = some none)
    {i : Info} {l r : Expr}
    (shape : f.fn = ⟨f.key,[⟨"this",.ptr (.record cls),false⟩],.bool,
      .seq [.block [.ret (some (.binary i (if equal then "==" else "!=") l r))]],true⟩)
    (direct : isVirtual f.key = false) (ty : i.ty = .bool)
    (plan : let cur := body cls a .none m
            let op := if equal then "==" else "!="
            ∀ k vs, CoreLife.outgoing p (.live (.eval (.binary i op l r) :: k) vs cur) =
              [.live (.eval l :: .eval r :: .binary i op false :: k) vs cur,
               .live (.eval r :: .eval l :: .binary i op true :: k) vs cur])
    (read : Eval p l (body cls a .none m) (.ptr (baseAddress q)) (body cls a .none m))
    (null : Eval p r (body cls a .none m) (.ptr .null) (body cls a .none m)) :
    FieldEffect p f.key a [] m m (boolean (if equal then q.isNone else !q.isNone)) 1 := by
  intro i' order stack k vs gathered dispatch room
  have root := slot.direct
  have self : Callable m cls a :=
    ⟨root.runtime,root.mostDerived,root.checkCall (.inl active),root.recordName⟩
  apply Definition.observe shape direct self dispatch room gathered
  have nz := (Array.getElem?_eq_some_iff.mp guard).choose
  have guard' : (body cls a .none m).blocks[0]? = some none := (prior nz).trans guard
  cases equal with
  | false => exact NullTest.nonempty (valid release) guard' ty plan read null
  | true => exact NullTest.vacant (valid release) guard' ty plan read null

end Transfer.Pointer
