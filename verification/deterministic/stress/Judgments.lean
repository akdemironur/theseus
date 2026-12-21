import Lean

/-! Compare the statements contributed by two separately loaded payloads.
Neither file is imported into the other proof's environment. The caller
must also compare the common imports, in particular the program data. -/

open Lean

namespace Judgments

def select (data : ModuleData) (name : Name) : IO ConstantInfo := do
  let #[info] := data.constants.filter (·.name == name)
    | throw <| IO.userError s!"ambiguous or missing declaration {name}"
  unless !info.type.hasMVar && !info.type.hasFVar && !info.type.hasLooseBVars do
    throw <| IO.userError s!"open declaration {name}"
  return info

def same (a b : ConstantInfo) : Bool :=
  a.name == b.name && a.levelParams == b.levelParams && Expr.equal a.type b.type &&
    match a, b with
    | .thmInfo _, .thmInfo _ => true
    | .defnInfo x, .defnInfo y =>
      a.name == `Stress.expected && Expr.equal x.value y.value
    | _, _ => false

def compare (left right : System.FilePath) (names : List String) : IO Unit := do
  let (a, _) ← readModuleData left
  let (b, _) ← readModuleData right
  for raw in names do
    let name := raw.toName
    let x ← select a name
    let y ← select b name
    unless same x y do throw <| IO.userError s!"changed statement or local specification {name}"
    IO.println raw

end Judgments

def main (args : List String) : IO Unit := do
  let left :: right :: names := args | throw <| IO.userError "two object paths required"
  if left == right || names.isEmpty || names.eraseDups != names then
    throw <| IO.userError "two distinct objects and distinct root names required"
  Judgments.compare ⟨left⟩ ⟨right⟩ names
