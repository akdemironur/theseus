import Theseus.Memory

namespace Theseus

abbrev Checked := Except Fault

def boolean (b : Bool) : Value := .num (if b then 1 else 0)

def truth : Value → Checked Bool
  | .num n => .ok (n != 0)
  | .ptr a => .ok (a != .null)
  | _ => .error (.unsupported "expected a contextual conversion to bool")

def Ty.bits : Ty → Nat
  | .long | .ulong => 64
  | _ => 32

def Ty.signed (t : Ty) := t == .int || t == .long

def Ty.modulus (t : Ty) : Int := 2 ^ t.bits

/-- [conv.integral]. This is also the wrapping rule for unsigned operations. -/
def convert (t : Ty) (n : Int) : Value :=
  let u := n % t.modulus
  if t == .bool then boolean (n != 0)
  else if t.signed && u >= t.modulus / 2 then .num (u - t.modulus)
  else .num u

def arithmetic (t : Ty) (n : Int) : Checked Value :=
  if t.signed && (n < -(t.modulus / 2) || n >= t.modulus / 2) then
    .error (.ub "signed integer overflow")
  else .ok (convert t n)

def literal (i : Info) (n : Int) : Value :=
  match i.ty with
  | .ptr _ => .ptr .null
  | _ => convert i.ty n

def castValue (m : Memory) (t : Ty) (kind : String) (v : Value) : Checked Value := do
  match kind with
  | "LValueToRValue" => m.load v
  | "IntegralCast" =>
    let .num n := v | throw (.unsupported "non-integer integral conversion")
    return convert t n
  | "IntegralToBoolean" | "PointerToBoolean" => return boolean (← truth v)
  | "ToVoid" => return .unit
  | "NoOp" | "CXXBindTemporaryExpr" | "MaterializeTemporaryExpr" => return v
  | "NullToPointer" => return .ptr .null
  | "ArrayToPointerDecay" => m.address v
  | "PointerToIntegral" => m.toInteger v
  | "IntegralToPointer" =>
    let .ptr base := t | throw (.unsupported "invalid pointer target")
    m.toPointer v (some base)
  | _ => throw (.unsupported s!"conversion {kind}")

def comparison (op : String) (x y : Int) : Checked Value :=
  match op with
  | "==" => .ok (boolean (x == y))
  | "!=" => .ok (boolean (x != y))
  | "<" => .ok (boolean (x < y))
  | ">" => .ok (boolean (x > y))
  | "<=" => .ok (boolean (x <= y))
  | ">=" => .ok (boolean (x >= y))
  | _ => .error (.unsupported s!"binary operator {op}")

def integerOp (t : Ty) (op : String) (x y : Int) : Checked Value := do
  let ux := (x % t.modulus).toNat
  let uy := (y % t.modulus).toNat
  match op with
  | "+" => arithmetic t (x + y)
  | "-" => arithmetic t (x - y)
  | "*" => arithmetic t (x * y)
  | "/" | "%" =>
    if y == 0 then throw (.ub "division or remainder by zero")
    let q ← arithmetic t (x.tdiv y)
    return if op == "/" then q else .num (x.tmod y)
  | "<<" | ">>" =>
    if y < 0 || y >= (t.bits : Int) then throw (.ub "invalid shift count")
    let factor : Int := 2 ^ y.toNat
    -- [expr.shift] rounds a negative right shift toward negative infinity.
    return convert t (if op == "<<" then x * factor else x / factor)
  | "&" => return convert t (ux &&& uy : Nat)
  | "|" => return convert t (ux ||| uy : Nat)
  | "^" => return convert t (ux ^^^ uy : Nat)
  | _ => comparison op x y

def binaryValue (m : Memory) (t : Ty) (op : String) (a b : Value) : Checked Value := do
  if op == "," then return b
  match a, b with
  | .num x, .num y => integerOp t op x y
  | .ptr _, .num n =>
    match op with
    | "+" => m.offset a n
    | "-" => m.offset a (-n)
    | "[]" => m.deref (← m.offset a n)
    | _ => throw (.unsupported s!"pointer operation {op}")
  | .num n, .ptr _ =>
    match op with
    | "+" => m.offset b n
    | "[]" => m.deref (← m.offset b n)
    | _ => throw (.unsupported s!"pointer operation {op}")
  | .ptr x, .ptr y =>
    if op == "-" then return .num (← m.diff a b)
    if let some (left, right) := m.relative x y then return ← comparison op left right
    if m.uncertainBaseLayout x y then throw (.unsupported "layout-dependent base pointer comparison")
    if op == "==" || op == "!=" then return boolean (op == "!=")
    throw (.unsupported "ordering unrelated pointers")
  | _, _ => throw (.unsupported s!"invalid operand category for {op}")

def isAssign (op : String) : Bool :=
  ["=", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>="].contains op

def binaryOp (m : Memory) (t : Ty) (op : String) (a b : Value) :
    Checked (Memory × Value) := do
  if isAssign op then
    let v ← if op == "=" then pure b else
      binaryValue m t (op.dropEnd 1).toString (← m.load a) b
    return (← m.write a v, a)
  return (m, ← binaryValue m t op a b)

def unaryOp (m : Memory) (t : Ty) (op : String) (post : Bool) (v : Value) :
    Checked (Memory × Value) := do
  match op with
  | "!" => return (m, boolean (!(← truth v)))
  | "+" => return (m, v)
  | "&" => return (m, ← m.address v)
  | "*" => return (m, ← m.deref v)
  | "++" | "--" =>
    let old ← m.load v
    let x ← binaryValue m t (if op == "++" then "+" else "-") old (.num 1)
    return (← m.write v x, if post then old else v)
  | "-" | "~" =>
    let .num n := v | throw (.unsupported s!"invalid operand for {op}")
    if op == "~" then return (m, convert t (-n - 1))
    return (m, ← arithmetic t (-n))
  | _ => throw (.unsupported s!"unary operator {op}")

end Theseus
