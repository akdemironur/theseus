import Theseus.Evaluation

namespace Theseus.Scalar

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

def region? (p : Program) (i : Info) (op : String) (a b : Expr) : Option Term := do
  guard (reversible op)
  let t ← lower? p (.binary i op a b)
  guard t.hasCall
  return t

theorem region_iff : region? p i op a b = some t ↔ Region p i op a b t := by
  simp [region?, Region, ← lower_iff, Option.bind_eq_some_iff, guard]

end Theseus.Scalar
