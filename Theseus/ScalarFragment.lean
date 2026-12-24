import Theseus.Control

namespace Theseus.Scalar

def integral : Ty → Bool
  | .uchar | .int | .uint | .long | .ulong | .bool => true
  | _ => false

def conversion (kind : String) : Bool :=
  ["NoOp", "LValueToRValue", "IntegralCast", "IntegralToBoolean"].contains kind

def join? (i : Info) (op : String) : Option Join :=
  if reversible op then some (.free i op)
  else if [",", "<<", ">>"].contains op then some (.ordered i op)
  else if op == "&&" then some (.logical i true)
  else if op == "||" then some (.logical i false)
  else none

/-- The grammar of one scalar region in the elaborated AST. The only
writes in this grammar are inside a called function. In particular there
is no rule for an exposed assignment or increment, even on different
objects. Scheduling cannot resolve an unsequenced conflict. Other calls retain the existing parameter-group semantics. -/
inductive Form (p : Program) : Expr → Term → Prop where
  | lit : integral i.ty → Form p (.lit i n) (.atom (.lit i n))
  | var : integral i.ty → Form p (.var i x) (.atom (.var i x))
  | call : integral i.ty → isMethod p f = false →
      Form p (.call i f []) (.atom (.call i f []))
  | invoke : integral i.ty → isMethod p f = false → Form p e t →
      Form p (.call i f [e]) (.one (.invoke i f) t)
  | cast : integral i.ty → conversion kind → Form p e t →
      Form p (.cast i kind e) (.one (.cast i kind) t)
  | binary : integral i.ty → join? i op = some j → Form p a l → Form p b r →
      Form p (.binary i op a b) (.two j l r)

def lower? (p : Program) : Expr → Option Term
  | e@(.lit i _) | e@(.var i _) => if integral i.ty then some (.atom e) else none
  | e@(.call i f []) =>
    if integral i.ty && !isMethod p f then some (.atom e) else none
  | .call i f [e] => do
    guard (integral i.ty && !isMethod p f)
    return .one (.invoke i f) (← lower? p e)
  | .cast i kind e => do
    guard (integral i.ty && conversion kind)
    return .one (.cast i kind) (← lower? p e)
  | .binary i op a b => do
    guard (integral i.ty)
    return .two (← join? i op) (← lower? p a) (← lower? p b)
  | _ => none

theorem lower_complete (h : Form p e t) : lower? p e = some t := by
  induction h <;> simp_all [lower?, guard]

theorem lower_sound (h : lower? p e = some t) : Form p e t := by
  fun_induction lower? p e generalizing t
    <;> simp [guard, Option.bind_eq_some_iff] at h <;> grind [Form]

theorem lower_iff : lower? p e = some t ↔ Form p e t :=
  ⟨lower_sound, lower_complete⟩

/-- The additional entry rule is for unsequenced forks containing an
invocation. Ordered roots descend normally until such a fork is reached. -/
def Term.hasCall : Term → Bool
  | .atom (.call ..) | .one (.invoke ..) _ => true
  | .one _ t => t.hasCall
  | .two _ l r => l.hasCall || r.hasCall
  | _ => false

def Region (p : Program) (i : Info) (op : String) (a b : Expr) (t : Term) : Prop :=
  reversible op = true ∧ Form p (.binary i op a b) t ∧ t.hasCall = true

def region? (p : Program) (i : Info) (op : String) (a b : Expr) : Option Term := do
  guard (reversible op)
  let t ← lower? p (.binary i op a b)
  guard t.hasCall
  return t

theorem region_iff : region? p i op a b = some t ↔ Region p i op a b t := by
  simp [region?, Region, ← lower_iff, Option.bind_eq_some_iff, guard]

end Theseus.Scalar
