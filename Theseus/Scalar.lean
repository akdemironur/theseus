import Theseus.Operators

namespace Theseus.Scalar

/-! One activation of a scalar expression. An occurrence is identified by
its position in the tree, never by comparing syntax or returned values.
A finished child retains the *Value*, including an address for a glvalue.
Only the explicit conversion action can turn that address into a read. -/

inductive Unary where
  | cast (i : Info) (kind : String)
  | invoke (i : Info) (name : String)

inductive Join where
  | free (i : Info) (op : String)
  | ordered (i : Info) (op : String)
  | logical (i : Info) (need : Bool)

inductive Term where
  | done (v : Value)
  | atom (e : Expr)
  | one (u : Unary) (child : Term)
  | two (j : Join) (left right : Term)

/-- The action is executed by the ordinary machine. In particular, calling
a function does not release the context until it returns normally. -/
inductive Action where
  | eval (e : Expr)
  | apply (u : Unary) (v : Value)
  | combine (j : Join) (l r : Value)
  | short (j : Join) (l : Value)

inductive Context where
  | top
  | under (u : Unary) (c : Context)
  | left (j : Join) (c : Context) (r : Term)
  | right (j : Join) (l : Term) (c : Context)

def Context.fill : Context → Value → Term
  | .top, v => .done v
  | .under u c, v => .one u (c.fill v)
  | .left j c r, v => .two j (c.fill v) r
  | .right j l c, v => .two j l (c.fill v)

/-- [expr.log.and], [expr.log.or]. An invalid condition also blocks
entry to the right, and is diagnosed by the condition action. -/
def Join.demand : Join → Value → Bool
  | .logical _ need, v =>
    match truth v with
    | .ok b => b == need
    | .error _ => false
  | _, _ => true

/-- Only unsequenced operands may make progress on the right with an
unfinished left operand. The deterministic subrelation sets any=false. -/
inductive Allows (any : Bool) : Join → Term → Prop where
  | free : any = true → Allows any (.free i op) l
  | ordered : j.demand v = true → Allows any j (.done v)

/-- [intro.execution]/10–11. Context closure is independent of the
enumerator. A parent consumes completed children in their syntactic roles,
regardless of which was evaluated first. -/
inductive Ready (any : Bool) : Term → Action → Context → Prop where
  | atom : Ready any (.atom e) (.eval e) .top
  | apply : Ready any (.one u (.done v)) (.apply u v) .top
  | combine : j.demand l = true →
      Ready any (.two j (.done l) (.done r)) (.combine j l r) .top
  | short : j.demand l = false →
      Ready any (.two j (.done l) r) (.short j l) .top
  | under : Ready any t a c → Ready any (.one u t) a (.under u c)
  | left : Ready any l a c → Ready any (.two j l r) a (.left j c r)
  | right : Allows any j l → Ready any r a c →
      Ready any (.two j l r) a (.right j l c)

abbrev Pick := Action × Context

end Theseus.Scalar
