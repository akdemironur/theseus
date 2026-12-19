import Theseus.Logic.Arguments
import Theseus.Logic.IndexedRules
import Theseus.Logic.CounterAPI

/-! Normal expression evaluation with ordinary dispatch. Unlike plain
`Eval` this permits method calls whose continuation excludes changes of
dispatch phase. Nested operand evaluation may consume temporary storage. -/
namespace Theseus.Logic.Indexed

def OrdinaryEval (p : Program) (e : Expr) (m : Memory) (v : Value) (out : Memory) :=
  ∀ k vs, Object.Ordinary k →
    To p (.live (.eval e :: k) vs m) (.live k (v :: vs) out)

namespace OrdinaryEval
variable {p : Program} {m mid out : Memory} {v x y : Value}
  {e l r : Expr} {name : String} {i : Info} {a : Addr} {b : Block} {g : Nat}
  {t : Ty} {k : Code} {vs : Stack}

theorem plain (h : Eval p e m v out) : OrdinaryEval p e m v out := fun k vs _ => h k vs

theorem call2 (first : Eval p l m x m) (second : Eval p r m y m)
    (run : ∀ order stack vs k, gather order stack = ([x,y],vs) → Object.Ordinary k →
      To p (.live (.invoke i name order :: k) stack m) (.live k (v::vs) out)) :
    OrdinaryEval p (.call i name [l,r]) m v out := by
  intro k vs phase
  exact Arguments.call2 (C := fun s => To p s (.live k (v::vs) out))
    (fun _ _ step tail => step.trans tail)
    (Segment.next (w := []) (v := []) (fun _ _ => rfl)) first second
    (fun order stack hd => run order stack vs k hd phase)

theorem load (eval : OrdinaryEval p e m (.loc a) out)
    (h : Slot out a b g t .live v) (readable : v ≠ .uninit) :
    OrdinaryEval p (.cast i "LValueToRValue" e) m v out := by
  intro k vs phase
  have ok : castValue out i.ty "LValueToRValue" (.loc a) = .ok v := h.load readable
  refine To.step (u := .live (.eval e :: .cast i "LValueToRValue" :: k) vs m) rfl rfl ?_
  refine (eval (.cast i "LValueToRValue" :: k) vs phase).trans (Segment.one ?_ rfl)
  change [applyCast i "LValueToRValue" k (.loc a :: vs) out] = _
  simp [applyCast,pop,ok,Bind.bind,Except.bind,checked]
  rfl

/-- Assignment executes the right operand before the left, with the
store produced by the first passed into the second. -/
theorem assign (rhs : OrdinaryEval p r m v mid) (lhs : OrdinaryEval p l mid (.loc a) out)
    (h : Slot out a b g t .live x) :
    OrdinaryEval p (.binary i "=" l r) m (.loc a) (put out a b v) := by
  intro k vs phase
  refine To.step (u := .live (.eval r :: .eval l :: .binary i "=" true :: k) vs m) rfl rfl ?_
  refine (rhs (.eval l :: .binary i "=" true :: k) vs phase).trans ((lhs (.binary i "=" true :: k) (v::vs) phase).trans (Segment.one ?_ rfl))
  change [applyBinary i "=" true k (.loc a :: v :: vs) out] = _
  have ok : binaryOp out i.ty "=" (.loc a) v = .ok (put out a b v,.loc a) := by
    simp [binaryOp,show isAssign "=" = true by rfl,h.modifiable,h.write,
      Bind.bind,Except.bind,Pure.pure,Except.pure]
  simp [applyBinary,operands,ok]

theorem discard (h : OrdinaryEval p e m v out) (phase : Object.Ordinary k) :
    To p (.live (.exec (.eval e) :: k) vs m) (.live k vs out) := by
  refine To.step (u := .live (.eval e :: .drop :: k) vs m) rfl rfl ?_
  exact (h (.drop :: k) vs phase).trans (Segment.one rfl rfl)

end OrdinaryEval
end Theseus.Logic.Indexed
