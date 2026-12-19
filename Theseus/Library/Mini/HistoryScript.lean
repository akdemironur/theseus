import Theseus.Library.Mini.HistoryRules
import Theseus.Library.Reverse.ClientArray

/-! Operand discharge for the sublanguage whose preconditions hold in
every reachable vector state. No initial size, capacity or failure
schedule is fixed. Other methods use the state-dependent Operand rules. -/
namespace Theseus.Library.Mini.History
open Logic Logic.Indexed

inductive Action where
  | size
  | capacity
  | clear
  | reserve (move : Bool) (amount : Nat) (arg : String)

structure Line where
  id : String
  pos : String
  action : Action

def Line.op (l : Line) : Op := match l.action with
  | .size => .size
  | .capacity => .capacity
  | .clear => .clear
  | .reserve move amount _ => .reserve move amount

def Line.valid (l : Line) : Prop := match l.action with
  | .reserve _ amount _ => Fits amount
  | _ => True

def target (id pos : String) := Expr.var ⟨ty,.lvalue,pos⟩ id

def direct (id pos : String) :=
  Expr.unary ⟨.ptr ty,.prvalue,pos⟩ "&" false (target id pos)

def reader (id pos : String) := Expr.unary ⟨.ptr ty,.prvalue,pos⟩ "&" false
  (.cast ⟨ty,.lvalue,pos⟩ "NoOp" (target id pos))

def Line.call (id : String) (l : Line) : Call :=
  let int := Info.mk .int .prvalue l.pos
  let void := Info.mk .void .prvalue l.pos
  ⟨l.id,match l.action with
    | .size => .call int sizeName [reader id l.pos]
    | .capacity => .call int capacityName [reader id l.pos]
    | .clear => .call void clearName [direct id l.pos]
    | .reserve move amount arg => .call void (if move then reserveMoveName else reserveName)
        [direct id l.pos,.lit ⟨.int,.prvalue,arg⟩ amount]⟩

variable {v : View} {s : Site} {q : State} {m : Memory} {p : Program} {pv : PlanView}
  {b : Budget} {borrow : Append.SourceView} {xs : List Line}

theorem Line.operand (live : v.live s q m) (name : m.lookup s.id = .ok (.loc s.loc))
    (l : Line) (fits : l.valid) : Operand p borrow s m q (l.call s.id).expr l.op := by
  have var : Eval p (target s.id l.pos) m (.loc s.loc) m := Eval.var name
  have ref : Eval p (direct s.id l.pos) m (.ptr s.loc) m :=
    Object.addressOf var (v.address live)
  have read : Eval p (reader s.id l.pos) m (.ptr s.loc) m := View.receiver (v := v) live var
  rcases l with ⟨id,pos,action⟩
  cases action with
  | size => exact .size read
  | capacity => exact .capacity read
  | clear => exact .clear ref
  | reserve move amount arg =>
    have lit : Eval p (.lit ⟨.int,.prvalue,arg⟩ amount) m (.num amount) m := by
      rw [← Automatic.Site.literal_int arg (show Fits amount from fits)]
      exact Eval.lit
    cases move
    · exact .reserve ref lit fits
    · exact .move ref lit fits

theorem script (live : v.live s q m) (name : m.lookup s.id = .ok (.loc s.loc))
    (valid : ∀ l ∈ xs, Line.valid l) :
    Admits p v pv borrow s m q b (xs.map (Line.call s.id)) (xs.map Line.op) := by
  induction xs generalizing m q b with
  | nil => exact .nil
  | cons l xs ih =>
    have inner : v.live s q m.enter :=
      v.extend live (fun _ _ _ => rfl) (v.runtime (m := m) live)
    refine .cons (Line.operand (v := v) inner ?_ l (valid _ List.mem_cons_self)) ?_
    · exact name
    intro out u c r d _ effect _ ready
    refine ih ready.vector ?_ (fun a mem => valid a (List.mem_cons_of_mem _ mem))
    simpa only [Memory.lookup,effect.added.scopes] using name

end Theseus.Library.Mini.History
