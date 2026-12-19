import Theseus.Library.Mini.HistoryEffect
import Theseus.Library.Mini.Read
import Theseus.Library.CatchBlock

/-! A history consists of deep-embedded member expressions. The caller
catches by value and discards each result. The logical record keeps the
result (including the exception code) and the actual lifetime word. -/
noncomputable section
namespace Theseus.Library.Mini.History
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

structure Spec (p : Program) (v : View) (pv : PlanView) (borrow : Append.SourceView) : Prop where
  bound : ∀ {s q m j}, v.live s q m → q.touches s j → j < m.blocks.size
  observe : Observers p v
  push : Push.Spec p v pv borrow
  reserve : Reserve.Spec p v pv
  move : Relocate.Spec p v pv
  drop : Removals p v pv

structure Ready (v : View) (pv : PlanView) (s : Site) (m : Memory) (q : State) (b : Budget) : Prop where
  vector : v.live s q m
  plan : pv.live q.plan m
  budget : b.Legal
  zero : m.blocks[0]? = some none

theorem Ready.enter {v pv s m q b} (h : Ready v pv s m q b) :
    Ready v pv s m.enter q b :=
  ⟨v.extend h.vector (fun _ _ _ => rfl) (v.runtime (m := m) h.vector),
    pv.extend h.plan (fun _ _ _ => rfl) (v.runtime (m := m) h.vector),h.budget,h.zero⟩

/-- A legal method expression in the current store. Reference arguments
may designate an independent object or borrow a current element. -/
inductive Operand (p : Program) (borrow : Append.SourceView) (s : Site) (m : Memory) :
    State → Expr → Op → Prop
  | size {q i e} : Eval p e m (.ptr s.loc) m → Operand p borrow s m q (.call i sizeName [e]) .size
  | capacity {q i e} : Eval p e m (.ptr s.loc) m →
      Operand p borrow s m q (.call i capacityName [e]) .capacity
  | access {q i e a x} {j : Nat} : Eval p e m (.ptr s.loc) m → Eval p a m (.num j) m → State.Borrow q j x →
      Operand p borrow s m q (.call i atName [e,a]) (.access j)
  | push {q i e a} {x : Item} : Eval p e m (.ptr s.loc) m → Eval p a m (.loc x.loc) m →
      Append.Input borrow m s q x → Operand p borrow s m q (.call i pushName [e,a]) (.push x)
  | reserve {q i e a n} : Eval p e m (.ptr s.loc) m → Eval p a m (.num n) m → Fits n →
      Operand p borrow s m q (.call i reserveName [e,a]) (.reserve false n)
  | move {q i e a n} : Eval p e m (.ptr s.loc) m → Eval p a m (.num n) m → Fits n →
      Operand p borrow s m q (.call i reserveMoveName [e,a]) (.reserve true n)
  | pop {q : State} {i e x} : Eval p e m (.ptr s.loc) m →
      Operand p borrow s m (q.push x) (.call i popName [e]) .pop
  | clear {q i e} : Eval p e m (.ptr s.loc) m →
      Operand p borrow s m q (.call i clearName [e]) .clear

def command (id : String) (e : Expr) := Stmt.attempt (.block [.eval e]) (Catch.arm id [])
structure Call where
  id : String
  expr : Expr

def commands (es : List Call) := es.map fun c => command c.id c.expr
def code (es : List Call) (k : Code) := (commands es).map Instr.exec ++ k

def slots (size count : Nat) := count * (9*(size+count)+27)

inductive Trace (s : Site) : Memory → State → Budget → List Op → Memory → State → Budget → List Record → Prop
  | nil (m q b) : Trace s m q b [] m q b []
  | cons {m mid out : Memory} {a q b u c r d ops v z rs} :
      Step m.blocks.size a q b u c r → Effect m mid s q u d → d ≤ 9*q.size+27 →
      Trace s mid u c ops out v z rs → Trace s m q b (a::ops) out v z (r::rs)

def events (rs : List Record) : Word := rs.flatMap Record.events

/-- Legality requires only the operand evaluations and method-specific
preconditions. It quantifies over fresh addresses and every admitted
result instead of requiring a particular final state. -/
inductive Admits (p : Program) (v : View) (pv : PlanView) (borrow : Append.SourceView) (s : Site) :
    Memory → State → Budget → List Call → List Op → Prop
  | nil {m q b} : Admits p v pv borrow s m q b [] []
  | cons {m : Memory} {q b a es ops} {e : Call} : Operand p borrow s m.enter q e.expr a →
      (∀ {out u c r d}, Step m.blocks.size a q b u c r → Effect m out s q u d →
        d ≤ 9*q.size+27 → Ready v pv s out u c → Admits p v pv borrow s out u c es ops) →
      Admits p v pv borrow s m q b (e::es) (a::ops)

def result (v : View) (pv : PlanView) (γ : GName) (s : Site) (m : Memory)
    (q : State) (b : Budget) (ops : List Op) : Ensures := fun exit out word =>
    iprop(∃ u : State, ∃ c : Budget, ∃ rs : List Record,
      ⌜exit = .fall ∧ word = events rs ∧ Ready v pv s out u c ∧ Trace s m q b ops out u c rs⌝ ∗
        usingPlan v pv γ s u c)

end Theseus.Library.Mini.History
