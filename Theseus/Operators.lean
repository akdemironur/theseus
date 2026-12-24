import Theseus.Memory

namespace Theseus

abbrev Checked := Except Fault

def boolean (b : Bool) : Value := .num (if b then 1 else 0)

def fpCheck : FP.Result α → Checked α
  | .ok v => .ok v
  | .error (.ub s) => .error (.ub s)
  | .error (.unsupported s) => .error (.unsupported s)

def Ty.fpFormat : Ty → Option FP.Format
  | .float32 => some .binary32
  | .float64 => some .binary64
  | _ => none

def truth : Value → Checked Bool
  | .num n => .ok (n != 0)
  | .fp f bits => fpCheck (FP.truth f bits)
  | .ptr a => .ok (a != .null)
  | _ => .error (.unsupported "expected a contextual conversion to bool")

def Ty.bits : Ty → Nat
  | .uchar => 8
  | .long | .ulong | .float64 => 64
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
  | .float32 => .fp .binary32 0
  | .float64 => .fp .binary64 0
  | _ => convert i.ty n

def floatingLiteral (ty : Ty) (decimal : String) : Checked Value := do
  let some fmt := ty.fpFormat | throw (.unsupported "expected floating literal type")
  return .fp fmt (← fpCheck (FP.ofDecimal fmt decimal))

def bitCast (t : Ty) (v : Value) : Checked Value := do
  match t, v with
  | .uint, .fp .binary32 b => return .num (← fpCheck (FP.rawBits .binary32 b))
  | .ulong, .fp .binary64 b => return .num (← fpCheck (FP.rawBits .binary64 b))
  | _, .num n =>
    let some fmt := t.fpFormat | throw (.unsupported "expected floating bit-cast target")
    if n < 0 then throw (.unsupported "expected unsigned bit pattern")
    return .fp fmt (← fpCheck (FP.rawBits fmt n.toNat))
  | _, _ => throw (.unsupported "unsupported bit-cast types")

def castValue (m : Memory) (t : Ty) (kind : String) (v : Value) : Checked Value := do
  match kind with
  | "LValueToRValue" => m.load v
  | "BitCast" => bitCast t v
  | "IntegralToFloating" =>
    let .num n := v | throw (.unsupported "expected integral operand")
    let some f := t.fpFormat | throw (.unsupported "expected floating target")
    return .fp f (← fpCheck (FP.ofInt f n))
  | "FloatingCast" =>
    let .fp f bits := v | throw (.unsupported "expected floating operand")
    let some dst := t.fpFormat | throw (.unsupported "expected floating target")
    return .fp dst (← fpCheck (FP.convert f dst bits))
  | "FloatingToIntegral" =>
    let .fp f bits := v | throw (.unsupported "expected floating operand")
    let lo := if t.signed then -(t.modulus / 2) else 0
    return .num (← fpCheck (FP.toInt f bits lo (lo + t.modulus - 1)))
  | "FloatingToBoolean" => return boolean (← truth v)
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
  | .fp f x, .fp g y =>
    if f != g then throw (.unsupported "missing floating conversion")
    if t == .bool then return boolean (← fpCheck (FP.cmp f op x y))
    return .fp f (← fpCheck (FP.arith f op x y))
  | .ptr _, .num n =>
    match op with
    | "+" => m.offset a n
    | "-" => m.offset a (-n)
    | "[]" => m.designate (← m.offset a n)
    | _ => throw (.unsupported s!"pointer operation {op}")
  | .num n, .ptr _ =>
    match op with
    | "+" => m.offset b n
    | "[]" => m.designate (← m.offset b n)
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
    m.modifiable a
    let v ← if op == "=" then pure b else
      binaryValue m t (op.dropEnd 1).toString (← m.load a) b
    return (← m.write a v, a)
  return (m, ← binaryValue m t op a b)

def unaryOp (m : Memory) (t : Ty) (op : String) (post : Bool) (v : Value) :
    Checked (Memory × Value) := do
  match op with
  | "!" => return (m, boolean (!(← truth v)))
  | "+" => return (m, v)
  | "&" =>
    if let .ptr (.array elem n) := t then return ← m.arrayAddress v elem n
    return (m, ← m.address v)
  | "*" => return (m, ← m.designate v)
  | "++" | "--" =>
    m.modifiable v
    let old ← m.load v
    let one ← match old with
      | .fp f _ => do pure (.fp f (← fpCheck (FP.ofInt f 1)))
      | _ => pure (.num 1)
    let x ← binaryValue m t (if op == "++" then "+" else "-") old one
    return (← m.write v x, if post then old else v)
  | "-" | "~" =>
    if let .fp f bits := v then
      if op == "-" then return (m, .fp f (← fpCheck (FP.neg f bits)))
    let .num n := v | throw (.unsupported s!"invalid operand for {op}")
    if op == "~" then return (m, convert t (-n - 1))
    return (m, ← arithmetic t (-n))
  | _ => throw (.unsupported s!"unary operator {op}")

end Theseus
