import Theseus.Framework.GuardedMethod
import Theseus.Framework.MethodBlock

/-! Return through a block containing ordinary pointer locals. Receiver
    dispatch remains a pointwise hypothesis on the given continuation. -/
namespace Theseus.Framework
open Logic Library Library.Method
variable {p : Program} {m mid out : Memory} {d : Definition p} {ss : List Stmt}
  {arg : Arg} {a : Addr} {cls : String} {v : Value} {i : Info} {result : Ty}
  {order : List Nat} {args vs : Stack} {k : Code}

theorem Definition.localReturn {n : Nat}
    (shape : d.fn = ⟨d.key,⟨"this",.ptr (.record cls),false⟩ :: arg.params,
      result,.seq [.block ss],true⟩)
    (plain : isVirtual d.key = false) (self : Callable m cls a) (one : arg.cost = 1)
    (valid : arg.valid m) (phase : dispatchPhase m (.loc a) k = .loc a)
    (room : m.blocks.size + 1 ≤ 2^31)
    (hd : gather order args = (.ptr a :: arg.values,vs))
    (run : Guarded p (body cls a arg m) ss (padded (frame cls a arg out) n) v) :
    To p (.live (.invoke i d.key order :: k) args m)
      (.live k (v :: vs) (padded out (n+1))) := by
  have found := d.found
  rw [shape] at found
  rw [← one] at room
  refine (enter_checked plain found phase self.runtime room valid self.derived self.valid
    self.name hd).trans ?_
  refine Arguments.seq.trans (Arguments.block.trans ((run _ _).trans ?_))
  refine To.step (u := .live (.leave :: .barrier :: k) (v :: vs)
    (padded (frame cls a arg out) n)) rfl rfl ?_
  exact (leave_padded one _).trans (Segment.one rfl rfl)

theorem Guarded.pointerReturn {id : String} {t : Ty} {e : Expr}
    (read : Eval p e (savedPtr m id t a) v (savedPtr m id t a)) :
    Guarded p (savedPtr m id t a) [.ret (some e)] (padded m 1) v := by
  have idle : (savedPtr m id t a).actions = [] := by
    have empty : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
    simp [Memory.actions,savedPtr,PointerLocal.place,empty]
  exact PointerLocal.leave ▸ Guarded.returnValue read idle

end Theseus.Framework
