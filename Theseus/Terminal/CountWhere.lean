import Lean.Data.Json

/-! A conjunction of comparisons on the current element. No user-supplied
    expression or operator text is spliced into the generated Lean. -/
namespace Theseus.Terminal.Query.CountWhere
open Lean (Json toJson)

inductive Op where
  | eq | ne | lt | le | gt | ge
  deriving BEq, Inhabited

inductive Operand where
  | key
  | literal (value : Int)
  deriving BEq, Inhabited

structure Clause where
  op : Op
  rhs : Operand
  deriving BEq, Inhabited

private def Op.spelling : Op → String × String
  | .eq => ("==", "=")
  | .ne => ("!=", "≠")
  | .lt => ("<", "<")
  | .le => ("<=", "≤")
  | .gt => (">", ">")
  | .ge => (">=", "≥")

private def clause (row : Json) : Except String Clause := do
  let .arr #[.str name, value] := row | throw "Expected [operator, operand] for each comparison"
  let ops : List Op := [.eq, .ne, .lt, .le, .gt, .ge]
  let some op := ops.find? (fun o => o.spelling.1 == name)
    | throw "Use ==, !=, <, <=, > or >= as the operator"
  if value == .str "key" then return ⟨op, .key⟩
  let .ok n := value.getInt? | throw "Use \"key\" or a signed 32-bit integer as the operand"
  unless -2147483648 ≤ n && n ≤ 2147483647 do throw "Operand outside signed 32-bit range"
  return ⟨op, .literal n⟩

def parse (s : String) : Except String (List Clause) := do
  let .arr rows ← Json.parse s | throw "Expected a JSON array of comparisons"
  unless 1 ≤ rows.size && rows.size ≤ 4 do throw "Supply 1 to 4 comparisons"
  let clauses ← rows.toList.mapM clause
  unless clauses.eraseDups == clauses do throw "Comparisons must be distinct"
  return clauses

def encode (clauses : List Clause) : String :=
  (Json.arr (clauses.toArray.map fun c =>
    let value := match c.rhs with
      | .key => Json.str "key"
      | .literal n => toJson n
    Json.arr #[.str c.op.spelling.1, value])).compress

def objective (clauses : List Clause) : String :=
  let terms := clauses.map fun c =>
    let rhs := match c.rhs with
      | .key => "key"
      | .literal n => s!"({n} : Int)"
    s!"x {c.op.spelling.2} {rhs}"
  let pred := if terms.isEmpty then "True" else String.intercalate " ∧ " terms
  s!"xs.countP (fun x => decide ({pred}))"

def count (clauses : List Clause) (xs : List Int) (key : Int) : Nat :=
  xs.countP fun x => clauses.all fun c =>
    let y := match c.rhs with
      | .key => key
      | .literal n => n
    match c.op with
    | .eq => x == y
    | .ne => x != y
    | .lt => x < y
    | .le => x ≤ y
    | .gt => x > y
    | .ge => x ≥ y

end Theseus.Terminal.Query.CountWhere
