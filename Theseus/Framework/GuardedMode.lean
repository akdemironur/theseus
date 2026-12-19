import Theseus.Framework.GuardedMethod
import Theseus.Framework.SelectionMode

namespace Theseus.Framework
open Library.Method Logic Logic.Indexed

variable {p : Program} {m : Memory} {a d root : Addr} {b : Block} {g n : Nat}
  {cls : String} {arg : Arg} {i h : Info} {l r : Expr} {x y : Int}
  {e : Expr} {v : Value}

theorem methodEq (eq : x = y) : integerOp .bool "==" x y = .ok (.num 1) := by
  rw [eq]
  simp [integerOp,comparison,boolean]

theorem methodNe (ne : x ≠ y) : integerOp .bool "==" x y = .ok (.num 0) := by
  simp [integerOp,comparison,boolean,ne]

theorem methodIndex (cell : Slot m d b g .int .live (.num x)) (plain : b.elements = none)
    (ptr : Eval p l (body cls root arg m) (.ptr a) (body cls root arg m))
    (idx : Eval p r (body cls root arg m) (.num n) (body cls root arg m))
    (atIndex : d = advance a n) :
    Eval p (.binary i "[]" l r) (body cls root arg m) (.loc d) (body cls root arg m) := by
  subst d
  exact eval_subscript ptr idx (Library.Method.slot cell) plain

theorem methodElement
    (ptr : Eval p l (body cls root arg m) (.ptr a) (body cls root arg m))
    (idx : Eval p r (body cls root arg m) (.num n) (body cls root arg m))
    (cell : Slot m (advance a n) b g .int .live (.num x)) (plain : b.elements = none) :
    Eval p (.cast h "LValueToRValue" (.binary i "[]" l r))
      (body cls root arg m) (.num x) (body cls root arg m) :=
  eval_read (methodIndex cell plain ptr idx rfl) (Library.Method.slot cell)
    (by intro h; cases h)

theorem Guarded.ret (read : Eval p e (body cls root arg m) v (body cls root arg m)) :
    Guarded p (body cls root arg m) [.ret (some e)] (frame cls root arg m) v :=
  Guarded.returnValue read rfl

theorem methodLiteral (ok : Theseus.literal i x = .num x) :
    Eval p (.lit i x) m (.num x) m := by
  rw [← ok]
  exact Eval.lit

theorem Guarded.last {out : Memory} {st : Stmt}
    (exec : Exec p st m (body cls root arg out))
    (read : Eval p e (body cls root arg out) v (body cls root arg out)) :
    Guarded p m [st,.ret (some e)] (frame cls root arg out) v :=
  Guarded.step exec (Guarded.ret read)

macro "cpp_guard_eval_step" : tactic =>
  `(tactic| first
    | (apply methodLiteral; rfl)
    | (apply Located.read; assumption)
    | (apply Library.Method.val; assumption)
    | exact Eval.var Library.Method.ref
    | (apply methodBinary
       case order => rfl
       case flat => rfl
       case ordinary => rfl
       case plain => rfl
       case comma => rfl)
    | (apply methodIndex; case cell => assumption)
    | apply methodElement
    | assumption
    | rfl
    | (apply methodEq; omega)
    | (apply methodNe; omega)
    | (unfold Fits; omega)
    | omega)

macro "cpp_guard_eval" : tactic => `(tactic| repeat' cpp_guard_eval_step)

macro "cpp_guard_step" : tactic =>
  `(tactic| first
    | (apply Guarded.early
       case one => solve | cpp_guard_eval
       case read => solve | cpp_guard_eval
       case idle => rfl)
    | (apply Guarded.allow; case zero => solve | cpp_guard_eval)
    | (apply Guarded.ret; cpp_guard_eval)
    | (first
       | (apply Guarded.last; case read => cpp_guard_eval)
       | apply Guarded.step
       case' exec =>
         first
         | (apply Located.increase; case field => assumption)
         | (apply Located.decrease; case field => assumption)
         | (apply Located.assign; case field => assumption)
         | (apply writeReference; case h => assumption)
         | (apply methodStore; case cell => assumption)
         all_goals cpp_guard_eval))

/-- An open body judgment before spatial introduction. All call orders
    and all surrounding continuations are quantified here. -/
def MethodRun (d : Definition p) (a : Addr) (arg : Arg) (m out : Memory) (v : Value) :=
  ∀ (i : Info) (k : Code) (vs : Stack) (order : List Nat) (stack : Stack),
    gather order stack = (.ptr a :: arg.values,vs) → Object.Ordinary k →
    m.blocks.size + arg.cost ≤ 2^31 →
    To p (.live (.invoke i d.key order :: k) stack m) (.live k (v :: vs) out)

theorem MethodRun.check {d : Definition p} {out mid : Memory} {barrier : Bool}
    {result : Ty} {ss : List Stmt}
    (object : Direct m a b cls) (live : b.phase = .live)
    (shape : d.fn = ⟨d.key, ⟨"this",.ptr (.record cls),false⟩ :: arg.params,
      result,.seq [.block ss],barrier⟩)
    (plain : isVirtual d.key = false) (valid : arg.valid m)
    (spent : padded mid arg.cost = out)
    (exec : Guarded p (body cls a arg m) ss (frame cls a arg mid) v) :
    MethodRun d a arg m out v := by
  subst out
  intro i _ _ _ _ hd phase room
  exact Guarded.invoke d shape plain object live valid phase room hd exec

macro "cpp_guard_invoke " receiver:term:arg : tactic =>
  `(tactic| (
    apply MethodRun.check $receiver
    case live => rfl
    case shape => rfl
    case plain => rfl
    case spent => rfl
    case' valid => try trivial))

macro "cpp_guard_run" : tactic => `(tactic| repeat' cpp_guard_step)

end Theseus.Framework
