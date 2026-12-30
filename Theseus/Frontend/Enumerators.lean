import Theseus.Frontend.Clang

/-! Project a small subset of class enumerators at their use sites. Only
    Clang evaluates constant expressions. An enum object never becomes an
    integer object, and an omitted initializer never supplies a guessed value. -/
namespace Theseus.Frontend.Enumerators
open Lean (Json)

structure Constant where
  name : String
  ty : String
  value : Nat

-- None marks a repeated ID. Do not fall back to matching by name or type.
abbrev Table := Std.HashMap String (Option Constant)

private def evaluated? (d : Json) : Option Constant := do
  let [x] := children d | none
  -- Clang can wrap the original ConstantExpr in the conversion to
  -- the underlying type. Require that it preserves the value below.
  let c ← if kind x == "ImplicitCastExpr" then do
      guard (str x "castKind" == "IntegralCast" && str x "valueCategory" == "prvalue" &&
        ["int", "unsigned int"].contains (qual x))
      let [c] := children x | none
      pure c
    else pure x
  guard (kind c == "ConstantExpr" && str c "valueCategory" == "prvalue")
  let n ← (str c "value").toNat?
  guard (n < 2^31 && !(qual d).isEmpty && !(str d "name").isEmpty)
  return ⟨str d "name", qual d, n⟩

def collect (table : Table) (e : Json) : Table := Id.run do
  if !(field e "fixedUnderlyingType").isNull || !(field e "scopedEnumTag").isNull ||
      (children e).any (fun d => (kind d).endsWith "Attr") then return table
  let mut table := table
  for d in children e do
    let id := str d "id"
    if kind d != "EnumConstantDecl" || id.isEmpty then continue
    let value := if table.contains id then none else evaluated? d
    table := table.insert id value
  return table

def resolve? (table : Table) (j : Json) : Option Constant := do
  let ref := field j "referencedDecl"
  guard (kind j == "DeclRefExpr" && kind ref == "EnumConstantDecl" &&
    str j "valueCategory" == "prvalue" && (children j).isEmpty)
  let some c ← table[str ref "id"]? | none
  guard (c.name == str ref "name" && c.ty == qual ref && c.ty == qual j)
  return c

private def literal (j : Json) (c : Constant) : Json :=
  Json.mkObj [("kind", .str "IntegerLiteral"), ("range", field j "range"),
    ("type", Json.mkObj [("qualType", .str "int")]), ("valueCategory", .str "prvalue"),
    ("value", .str (toString c.value))]

/-- Keep unsigned conversions visible to the usual integral checks. The
    conversion to int is already embodied by the literal. Array indices
    can be bare enum prvalues, even in a fully elaborated Clang AST. -/
def project (table : Table) : Nat → Json → Check Json
  | 0, _ => throw "enumerator projection nesting limit"
  | n+1, j => do
    if table.isEmpty then return j
    match kind j, children j with
    | "ImplicitCastExpr", [x] =>
      if str j "castKind" == "IntegralCast" && str j "valueCategory" == "prvalue" &&
          (field j "fpoptions").isNull then
        if let some c := resolve? table x then
          if qual j == "int" then return literal x c
          if qual j == "unsigned int" then return j.setObjVal! "inner" (.arr #[literal x c])
    | "ArraySubscriptExpr", [a, b] =>
      if let some c := resolve? table b then
        return j.setObjVal! "inner" (.arr #[← project table n a, literal b c])
    | _, _ => pure ()
    let mut j := j
    for key in ["inner", "array_filler"] do
      if let .ok xs := (field j key).getArr? then
        j := j.setObjVal! key (.arr (← xs.mapM (project table n)))
    return j

end Theseus.Frontend.Enumerators
