import Theseus.Framework.Occurrence
import Theseus.Logic.OrdinaryEval

/-! A dictionary is expanded into one materialized algorithm. Checking
compares the complete functions, even where no expression was selected as
a hole. Parameters, locals and exact operator definitions survive linking.
The expression itself records type, value category, conversions, dispatch
and operands. The law below uses the machine's actual continuation and
operand plans. Frame and result assertions belong to the public invocation
proved for the particular algorithm. -/
namespace Theseus.Framework.Algorithm
open Logic Logic.Indexed

inductive Role where
  | initialize | more | current | compare | update | advance | observe
  deriving DecidableEq, Repr

structure Hole where
  role : Role
  path : List Nat
  term : Expr
  slots : Nat

/-- This profile admits only normal, silent operations. An access can
still call a method, mutate a cursor or consume private storage. -/
structure Hole.Run (h : Hole) (p : Program) (m : Memory) (v : Value) (out : Memory) : Prop where
  eval : OrdinaryEval p h.term m v out
  cost : out.blocks.size = m.blocks.size + h.slots

structure Schema where
  fn : Func
  locals : List (List Nat × Param)
  operators : List Func
  records : List Record
  holes : List Hole

structure Checked (p : Program) (s : Schema) : Prop where
  body : p.funcs.find? (·.name == s.fn.name) = some s.fn
  operator : ∀ f ∈ s.operators, p.funcs.find? (·.name == f.name) = some f
  layout : ∀ r ∈ s.records, p.records.find? (·.name == r.name) = some r
  fresh : ((s.fn.params ++ s.locals.map Prod.snd).map Param.id).Nodup
  localAt : ∀ b ∈ s.locals, ∃ e, (Occurrence.Node.stmt s.fn.body).atPath b.1 =
    some (.stmt (.decl b.2 e))
  site : ∀ h ∈ s.holes, (Occurrence.Node.stmt s.fn.body).atPath h.path = some (.expr h.term)

variable {p q : Program} {s : Schema}

theorem Checked.link (c : Checked p s) (l : Header.Linked p q) : Checked q s :=
  ⟨l.function c.body, fun f mem => l.function (c.operator f mem),
    fun r mem => l.record (c.layout r mem), c.fresh, c.localAt, c.site⟩

theorem Checked.selected (c : Checked p s) (d : Definition p) (name : d.key = s.fn.name) :
    d.fn = s.fn := by
  have found := d.found
  rw [name,c.body] at found
  exact Option.some.inj found.symm

/-- Record an actual declaration index. An index cannot be inferred
from a function name unless a table position has also been witnessed. -/
def Checked.atHole (c : Checked p s) (root : Lean.Name) (d : Definition p)
    (name : d.key = s.fn.name) (i : Nat) (pos : p.funcs[i]? = some d.fn)
    (h : Hole) (mem : h ∈ s.holes) :
    Occurrence.At p ⟨root,h.path⟩ d.key d.signature i (.expr h.term) :=
  ⟨d,rfl,pos,rfl,by rw [c.selected d name]; exact c.site h mem⟩

/-- Eliminate the checked expansion on an actual selected operand. -/
theorem Checked.applyAt {m out : Memory} {v : Value} (c : Checked p s)
    (d : Definition p) (name : d.key = s.fn.name) (h : Hole) (mem : h ∈ s.holes)
    (run : h.Run p m v out) {e : Expr}
    (source : (Occurrence.Node.stmt d.fn.body).atPath h.path = some (.expr e)) :
    OrdinaryEval p e m v out ∧ out.blocks.size = m.blocks.size + h.slots := by
  rw [c.selected d name,c.site h mem] at source
  cases source
  exact ⟨run.eval,run.cost⟩

end Theseus.Framework.Algorithm
