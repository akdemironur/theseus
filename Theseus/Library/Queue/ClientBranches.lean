import Theseus.Library.Queue.ClientSyntax

/-! Client continuations for a method in a branch test. A pop may also
check the output through short-circuit disjunction after the call. -/

namespace Theseus.Library.Queue.Client
open Logic Logic.Indexed

variable {p : Program} {d : Layout} {s : Site} {n : Nat} {m : Memory} {a : Addr}
  {b : Block} {x : Int} {pos : String} {V : View} {k : Code} {vs : Stack}

theorem evalLiteral (fits : Fits x) : Eval p (lit pos x) m (.num x) m := by
  rw [← Automatic.Site.literal_int pos fits]
  exact .lit

theorem evalReceiver {observer : Bool} (live : V.live s n m)
    (binding : m.lookup d.queue = .ok (.loc s.loc)) :
    Eval p (d.receiver pos observer) m (.ptr s.loc) m := by
  apply Object.addressOf _ (V.address live)
  cases observer with
  | false => exact Eval.var binding
  | true => exact Eval.cast (Eval.var binding) (by decide) rfl

theorem evalOutput {row col : Nat} (binding : m.lookup d.out = .ok (.loc a))
    (slot : Slot m a b 0 .int .live (.num x)) :
    Eval p (d.read row col) m (.num x) m :=
  Indexed.eval_read (Eval.var binding) slot (by intro h; cases h)

theorem evalEqual {row col : Nat} (binding : m.lookup d.out = .ok (.loc a))
    (slot : Slot m a b 0 .int .live (.num x)) (fits : Fits x) :
    Eval p (d.unequal row col x) m (.num 0) m := by
  refine Eval.binary (evalOutput binding slot) (evalLiteral fits) rfl rfl rfl ?_
  have same : comparison "!=" x x = .ok (.num 0) := by simp [comparison,boolean]
  simp [binaryOp, show isAssign "!=" = false by rfl, binaryValue, integerOp, same,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

def rest (ss : List Stmt) := ss.map Instr.exec ++ [.leave,.endCall "main" .int]

theorem ordinary (ss : List Stmt) : Object.Ordinary (rest ss) := by
  intro m v
  induction ss with
  | nil => rfl
  | cons _ _ ih => exact ih

namespace Test
variable (t : Test) (d : Layout) (k : Code)

def done := Instr.choose (t.test d).info [.exec (t.reject d)] [.exec .skip] :: k

def compare := match t.mismatch d with
  | some rhs => Instr.choose (t.start d) [.push (.num 1)] [.eval rhs] :: t.done d k
  | none => t.done d k

def tail := if t.accepted then Instr.unary (t.start d) "!" false :: t.compare d k
            else t.compare d k

theorem ordinary (ok : Object.Ordinary k) : Object.Ordinary (t.tail d k) := by
  intro m v
  unfold tail compare
  split <;> split <;> exact ok m v

theorem enter :
    To p (.live (.exec (t.statement d) :: k) vs m)
      (.live (.eval (t.call d) :: t.tail d k) vs m) := by
  refine To.step (u := .live (.eval (t.test d) :: t.done d k) vs m) rfl rfl ?_
  unfold test tail compare
  cases t.mismatch d <;> cases t.accepted <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact .refl
  · exact Segment.one rfl rfl
  · exact Segment.one rfl rfl
  · rename_i rhs
    exact To.step (u := .live (.eval (.unary (t.start d) "!" false (t.call d)) ::
      .choose (t.start d) [.push (.num 1)] [.eval rhs] :: t.done d k) vs m)
        rfl rfl (Segment.one rfl rfl)

theorem pass (right : ∀ e, t.mismatch d = some e → Eval p e m (.num 0) m) :
    To p (.live (t.tail d k) (boolean t.accepted :: vs) m) (.live k vs m) := by
  have skip : To p (.live (t.done d k) (.num 0 :: vs) m) (.live k vs m) :=
    To.step rfl rfl (Exec.skip k vs)
  have test : To p (.live (t.compare d k) (.num 0 :: vs) m) (.live k vs m) := by
    unfold compare
    cases h : t.mismatch d with
    | none => exact skip
    | some e =>
      exact To.step (u := .live (.eval e :: t.done d k) vs m) rfl rfl
        ((right e h _ _).trans skip)
  unfold tail
  cases t.accepted with
  | false => exact test
  | true => exact To.step rfl rfl test

end Test
end Theseus.Library.Queue.Client
