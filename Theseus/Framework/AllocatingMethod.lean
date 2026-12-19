import Theseus.Framework.MethodBlock
import Theseus.Logic.Assignment

namespace Theseus.Framework
open Logic Library Library.Method
variable {p : Program} {m out : Memory} {i j : Info} {l r : Expr}

theorem cleanupAssignment {a : Addr} {b : Block} {g : Nat} {t : Ty} {v w : Value}
    (rhs : Eval p r m.enter v out.enter) (lhs : Eval p l out.enter (.loc a) out.enter)
    (slot : Indexed.Slot out.enter a b g t .live w) :
    Exec p (.eval (.cleanup i (.binary j "=" l r))) m (Indexed.put out a b v) := by
  intro k vs
  have write := Indexed.assign_after (i := j) rhs lhs slot
  refine To.step (u := .live (.eval (.cleanup i (.binary j "=" l r)) :: .drop :: k) vs m)
    rfl rfl ?_
  refine To.step (u := .live (.eval (.binary j "=" l r) :: .leave :: .drop :: k)
    vs m.enter) rfl rfl ?_
  exact (write _ _).trans ((Arguments.leave rfl).trans (Segment.one rfl rfl))

theorem Definition.mutator {d : Definition p} {arg : Arg} {cls : String} {s : Stmt}
    {a : Addr} {order : List Nat} {args vs : Stack} {k : Code}
    (shape : d.fn = ⟨d.key,⟨"this",.ptr (.record cls),false⟩ :: arg.params,
      .void,.seq [.block [s]],false⟩)
    (direct : isVirtual d.key = false) (notMain : d.key ≠ "main")
    (self : Callable m cls a) (phase : dispatchPhase m (.loc a) k = .loc a)
    (room : m.blocks.size + arg.cost ≤ 2^31) (valid : arg.valid m)
    (given : gather order args = (.ptr a :: arg.values,vs)) (mid : Memory)
    (run : Exec p s (body cls a arg m) mid)
    (scopes : mid.scopes = {} :: scope arg m.blocks.size :: m.scopes)
    (effect : mid.leave.leave = out) :
    To p (.live (.invoke i d.key order :: k) args m) (.live k (.unit :: vs) out) := by
  have found := d.found
  rw [shape] at found
  refine (enter_checked direct found phase self.runtime room valid self.derived self.valid
    self.name given).trans ?_
  refine Arguments.seq.trans (Arguments.block.trans ((run _ _).trans ?_))
  cases mid with
  | mk bs ss =>
    dsimp only at scopes
    subst ss
    refine (Arguments.leave rfl).trans ?_
    refine To.step (u := .live (.leave :: k) (.unit :: vs)
      ⟨bs,scope arg m.blocks.size :: m.scopes⟩) ?_ rfl ?_
    · change [fallthrough d.key .void _ _ _] = _
      simp [fallthrough,notMain]
      rfl
    rw [← effect]
    apply Arguments.leave
    have empty : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
    simp [Memory.actions,scope,empty]
end Theseus.Framework
