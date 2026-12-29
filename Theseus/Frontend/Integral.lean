import Theseus.Frontend.Types

/-! Check the integral part of Clang's elaboration on the x86-64 Linux target.
The source types still distinguish long and long long here. The operational
model can share a representation for the two *after* conversion. -/
namespace Theseus.Frontend.Integral
open Lean (Json)

inductive Kind where
  | bool | uchar | int | uint | long | ulong | llong | ullong
  deriving BEq, DecidableEq, Repr

def promote : Kind → Kind
  | .bool | .uchar => .int
  | t => t

/-- N4861 [expr.arith.conv]/1.5, specialized to these eight types.
    A signed long can represent every unsigned int. A signed long long
    cannot represent every unsigned long, despite its higher rank. -/
def common (a b : Kind) : Kind :=
  match promote a, promote b with
  | .ullong, _ | _, .ullong | .llong, .ulong | .ulong, .llong => .ullong
  | .llong, _ | _, .llong => .llong
  | .ulong, _ | _, .ulong => .ulong
  | .long, _ | _, .long => .long
  | .uint, _ | _, .uint => .uint
  | _, _ => .int

def rank : Kind → Nat
  | .bool => 0
  | .uchar => 1
  | .int | .uint => 2
  | .long | .ulong => 3
  | .llong | .ullong => 4

def signed : Kind → Bool
  | .int | .long | .llong => true
  | _ => false

def width : Kind → Nat
  | .bool => 1
  | .uchar => 8
  | .int | .uint => 32
  | _ => 64

def maximum (t : Kind) : Nat := 2 ^ (width t - (signed t).toNat) - 1

def unsignedVersion : Kind → Kind
  | .int => .uint
  | .long => .ulong
  | .llong => .ullong
  | t => t

/-- [conv.prom], including bool. All the sub-int types in this set are
    nonnegative, so comparing maxima suffices for representability. -/
def promotionRule (t : Kind) : Kind :=
  if rank t < rank .int then
    if maximum t ≤ maximum .int then .int else .uint
  else t

private def mixed (s u : Kind) : Kind :=
  if rank u ≥ rank s then u
  else if maximum u ≤ maximum s then s
  else unsignedVersion s

/-- The rank and representability rule, independent of the fast table. -/
def usualRule (a b : Kind) : Kind :=
  let x := promotionRule a
  let y := promotionRule b
  if signed x == signed y then (if rank x ≥ rank y then x else y)
  else if signed x then mixed x y else mixed y x

theorem promote_spec (t : Kind) : promote t = promotionRule t := by
  cases t <;> decide

theorem common_spec (a b : Kind) : common a b = usualRule a b := by
  cases a <;> cases b <;> decide

theorem common_comm (a b : Kind) : common a b = common b a := by
  cases a <;> cases b <;> rfl

private def named? (name : String) : Option Kind :=
  let n := name.trimAscii.toString
  let n := if n.startsWith "const " then (n.drop 6).toString else n
  match n with
  | "bool" => some .bool
  | "unsigned char" => some .uchar
  | "int" => some .int
  | "unsigned int" => some .uint
  | "long" => some .long
  | "unsigned long" => some .ulong
  | "long long" => some .llong
  | "unsigned long long" => some .ullong
  | _ => none

private def ty (j : Json) := named? (qual j)
private def cat (j : Json) := str j "valueCategory"

private def expect (s : Source) (j : Json) (t : Kind) (category := "prvalue") :
    Check Unit := do
  unless ty j == some t && cat j == category do
    s.reject j s!"inconsistent integral conversion: expected {repr t} {category}, got '{qual j}' {cat j}"

private def numeric (j : Json) : Bool :=
  kind j == "ImplicitCastExpr" && ["IntegralCast", "IntegralToBoolean"].contains (str j "castKind")

/-- Clang directly casts a loaded value to the final arithmetic type.
    Remove at most this conversion and the load to recover the original
    operand. Explicit cast expressions and nested operators are barriers. -/
private def original (j : Json) : Json := Id.run do
  let v := if numeric j then (children j).headD j else j
  if kind v == "ImplicitCastExpr" && str v "castKind" == "LValueToRValue" then
    return (children v).headD v
  return v

/-- Check loads even outside arithmetic, e.g. an implicit narrowing return.
    Explicit casts can change value category. Their implicit children are
    still checked. Non-integral conversions use the existing reader. -/
def checkCast (s : Source) (j x : Json) : Check Unit := do
  unless kind j == "ImplicitCastExpr" do return
  let some a := ty x | return
  let some b := ty j | return
  let k := str j "castKind"
  let valid : Bool := match k with
    | "LValueToRValue" => a == b && ["lvalue", "xvalue"].contains (cat x) && cat j == "prvalue"
    -- A move-eligible throw operand can acquire xvalue category before
    -- the load, as in `void fail(int code) { throw code; }`.
    | "NoOp" => a == b && (cat x == cat j || (cat x == "lvalue" && cat j == "xvalue"))
    | "IntegralCast" | "IntegralToBoolean" =>
      a != b && (k == "IntegralToBoolean") == (b == .bool) &&
      cat x == "prvalue" && cat j == "prvalue" && !numeric x
    | _ => false
  unless valid do s.reject j s!"inconsistent integral conversion: {k} from '{qual x}' to '{qual j}'"

def checkRef (s : Source) (j decl : Json) : Check Unit := do
  let some t := named? (splitReference (qual decl)).1 | return
  expect s j t "lvalue"

def comparisons := ["==", "!=", "<", ">", "<=", ">="]
def arithmeticOps := ["+", "-", "*", "/", "%", "&", "|", "^"] ++ comparisons
def assignmentOps := ["=", "+=", "-=", "*=", "/=", "%=", "<<=", ">>=", "&=", "|=", "^="]

private def contextualBool (s : Source) (j : Json) : Check Unit := do
  if (ty (original j)).isSome then expect s j .bool

def checkUnary (s : Source) (j x : Json) : Check Unit := do
  let some a := ty (original x) | return
  match str j "opcode" with
  | "+" | "-" | "~" =>
    expect s x (promote a)
    expect s j (promote a)
  | "!" =>
    expect s x .bool
    expect s j .bool
  | _ => return

/-- The assignment result designates the left operand. Its computation
    type may differ from that object type. Check both metadata fields
    before the reader separately checks whether the machine supports it. -/
def checkBinary (s : Source) (j x y : Json) : Check Unit := do
  let op := str j "opcode"
  if op == "," then return
  if op == "&&" || op == "||" then
    contextualBool s x
    contextualBool s y
    return ← expect s j .bool
  let some a := ty (original x) | return
  let some b := ty (original y) | return
  let assign := assignmentOps.contains op
  let compound := assign && op != "="
  unless (kind j == "CompoundAssignOperator") == compound do
    s.reject j "inconsistent integral conversion: compound operator kind"
  let shift := ["<<", ">>", "<<=", ">>="].contains op
  let t := if shift then promote a else common a b
  if assign then
    expect s x a "lvalue"
    expect s j a "lvalue"
    if !compound then return ← expect s y a
    for key in ["computeLHSType", "computeResultType"] do
      let entry := field j key
      let n := (field entry "desugaredQualType").getStr?.toOption.getD (str entry "qualType")
      unless named? n == some t do
        s.reject j s!"inconsistent integral conversion: {key} expected {repr t}, got '{n}'"
  else
    unless shift || arithmeticOps.contains op do return
    expect s x t
    expect s j (if comparisons.contains op then .bool else t)
  expect s y (if shift then promote b else t)

/-- [expr.cond] preserves matching glvalues and same-type prvalues
    (including bool and unsigned char). Only differing integral types
    require the usual arithmetic conversions. -/
def checkConditional (s : Source) (j c x y : Json) : Check Unit := do
  contextualBool s c
  let left := original x
  let right := original y
  let some a := ty left | return
  let some b := ty right | return
  let t := if a == b then a else common a b
  let category := if a == b && cat left == cat right then cat left else "prvalue"
  expect s j t category
  expect s x t category
  expect s y t category

end Theseus.Frontend.Integral
