/-! Integer semantics for the chosen C++20 binary32 and binary64 formats.
Each finite number is an exact integer multiple of its least positive subnormal.
The rounding step uses integer division, including for division of two values. -/

namespace Theseus.FP

inductive Format where
  | binary32 | binary64
  deriving Repr, BEq, DecidableEq, Inhabited

inductive Error where
  | ub (msg : String)
  | unsupported (msg : String)
  deriving Repr, BEq, DecidableEq, Inhabited

abbrev Result (α : Type) := Except Error α

def Format.fracBits : Format → Nat
  | .binary32 => 23
  | .binary64 => 52

def Format.expBits : Format → Nat
  | .binary32 => 8
  | .binary64 => 11

def Format.hidden (f : Format) : Nat := 2 ^ f.fracBits

def Format.signMask (f : Format) : Nat := 2 ^ (f.fracBits + f.expBits)

def Format.infinity (f : Format) : Nat := f.signMask - f.hidden

/-- One in units of the least positive subnormal (2⁻¹⁴⁹ or 2⁻¹⁰⁷⁴). -/
def Format.scale (f : Format) : Nat := 2 ^ (f.fracBits + 2 ^ (f.expBits - 1) - 2)

structure Parts where
  negative : Bool
  exponent : Nat
  fraction : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

def magnitude (f : Format) (bits : Nat) : Nat :=
  if bits < f.signMask then bits else bits - f.signMask

def signedBits (f : Format) (negative : Bool) (mag : Nat) : Nat :=
  if negative then f.signMask + mag else mag

def parts (f : Format) (bits : Nat) : Parts :=
  let mag := magnitude f bits
  ⟨decide (f.signMask ≤ bits), mag / f.hidden, mag % f.hidden⟩

def pack (f : Format) (p : Parts) : Nat :=
  signedBits f p.negative (f.hidden * p.exponent + p.fraction)

/-- Bit-casts between a floating value and an unsigned integer of matching width. -/
def rawBits (f : Format) (bits : Nat) : Result Nat :=
  if bits < 2 * f.signMask then .ok bits
  else .error (.unsupported "floating bit pattern does not fit its type")

inductive Category where
  | invalid | zero | subnormal | normal | infinity | quietNaN | signalingNaN
  deriving Repr, BEq, DecidableEq, Inhabited

def classify (f : Format) (bits : Nat) : Category :=
  let mag := magnitude f bits
  if bits ≥ 2 * f.signMask then .invalid
  else if mag = 0 then .zero
  else if mag < f.hidden then .subnormal
  else if mag < f.infinity then .normal
  else if mag = f.infinity then .infinity
  else if mag < f.infinity + f.hidden / 2 then .signalingNaN
  else .quietNaN

/-- Magnitude of a finite value in units of its format's least subnormal. -/
def Parts.units (p : Parts) (f : Format) : Nat :=
  match p.exponent with
  | 0 => p.fraction
  | e + 1 => (f.hidden + p.fraction) * 2 ^ e

def Format.maxUnits (f : Format) : Nat := (parts f (f.infinity - 1)).units f

/-- Round a nonnegative rational with positive denominator, breaking ties to even. -/
def roundEven (n d : Nat) : Nat :=
  let q := n / d
  let twice := 2 * (n % d)
  if twice > d ∨ (twice = d ∧ q % 2 = 1) then q + 1 else q

/-- Select a quantum of 2^e least subnormals, then round just once.
    Adding the hidden bit to the preceding exponent field carries across the
    subnormal boundary and across exponent boundaries without a special case. -/
def roundedMagnitude (f : Format) (n d : Nat) : Nat :=
  let e := (n / d).log2 - f.fracBits
  f.hidden * e + roundEven n (d * 2 ^ e)

def encodeUnits (f : Format) (negative : Bool) (n d : Nat) : Result Nat :=
  let mag := roundedMagnitude f n d
  if d = 0 then .error (.unsupported "zero denominator in floating encoding")
  else if mag < f.infinity then .ok (signedBits f negative mag)
  else .error (.unsupported "floating overflow")

def ofRatio (f : Format) (negative : Bool) (n d : Nat) : Result Nat :=
  encodeUnits f negative (n * f.scale) d

/-- Leave exact mathematical results beyond the largest finite value outside
    this fragment, even when rounding alone would still yield a finite value. -/
private def finiteResult (f : Format) (negative : Bool) (n d : Nat) : Result Nat :=
  if n > f.maxUnits * d then .error (.unsupported "floating overflow")
  else encodeUnits f negative n d

def ofInt (f : Format) (n : Int) : Result Nat :=
  if n.natAbs * f.scale > f.maxUnits then
    .error (.ub "integer outside floating-point range")
  else ofRatio f (n < 0) n.natAbs 1

private def withSign (negative : Bool) (n : Nat) : Int :=
  if negative then -(Int.ofNat n) else Int.ofNat n

/-- Bounds are inclusive and are tested *after* truncation toward zero. -/
def toInt (f : Format) (bits : Nat) (lo hi : Int) : Result Int :=
  if bits ≥ 2 * f.signMask then .error (.unsupported "invalid floating bit pattern")
  else if magnitude f bits ≥ f.infinity then
    .error (.ub "floating to integral conversion out of range (nonfinite)")
  else
    let p := parts f bits
    let n := withSign p.negative (p.units f / f.scale)
    if lo ≤ n ∧ n ≤ hi then .ok n
    else .error (.ub "floating to integral conversion out of range")

def convert (src dst : Format) (bits : Nat) : Result Nat := do
  let _ ← rawBits src bits
  if src = dst then return bits
  let p := parts src bits
  if magnitude src bits = src.infinity then return signedBits dst p.negative dst.infinity
  if magnitude src bits > src.infinity then
    throw (.unsupported "NaN conversion between floating formats")
  finiteResult dst p.negative (p.units src * dst.scale) src.scale

def truth (f : Format) (bits : Nat) : Result Bool := do
  let _ ← rawBits f bits
  return magnitude f bits != 0

def neg (f : Format) (bits : Nat) : Result Nat := do
  let _ ← rawBits f bits
  return signedBits f (bits < f.signMask) (magnitude f bits)

private def sum (f : Format) (sa sb : Bool) (x y : Nat) : Result Nat :=
  let z := withSign sa x + withSign sb y
  -- Only two negative zeros give a negative zero on exact cancellation.
  let negative := decide (z < 0) || (z == 0 && sa && sb)
  finiteResult f negative z.natAbs 1

def arith (f : Format) (op : String) (a b : Nat) : Result Nat := do
  let _ ← rawBits f a
  let _ ← rawBits f b
  if op == "/" && magnitude f b == 0 then throw (.ub "floating division by zero")
  if magnitude f a ≥ f.infinity ∨ magnitude f b ≥ f.infinity then
    throw (.unsupported "nonfinite floating arithmetic")
  let pa := parts f a
  let pb := parts f b
  let x := pa.units f
  let y := pb.units f
  let negative := pa.negative != pb.negative
  match op with
  | "+" => sum f pa.negative pb.negative x y
  | "-" => sum f pa.negative (!pb.negative) x y
  | "*" => finiteResult f negative (x * y) f.scale
  | "/" => finiteResult f negative (x * f.scale) y
  | _ => throw (.unsupported s!"floating arithmetic operator {op}")

/-- Magnitude bits increase with the represented value on the positive half.
    Taking the negative integer key on the other half coalesces the two zeros. -/
def cmp (f : Format) (op : String) (a b : Nat) : Result Bool := do
  let _ ← rawBits f a
  let _ ← rawBits f b
  let unordered := decide (magnitude f a > f.infinity ∨ magnitude f b > f.infinity)
  let x := withSign (a ≥ f.signMask) (magnitude f a)
  let y := withSign (b ≥ f.signMask) (magnitude f b)
  match op with
  | "==" => return !unordered && x == y
  | "!=" => return unordered || x != y
  | "<"  => return !unordered && x < y
  | "<=" => return !unordered && x ≤ y
  | ">"  => return !unordered && x > y
  | ">=" => return !unordered && x ≥ y
  | _ => throw (.unsupported s!"floating comparison operator {op}")

private def stripSign (s : String) : Bool × String :=
  if s.startsWith "-" then (true, (s.drop 1).toString)
  else if s.startsWith "+" then (false, (s.drop 1).toString)
  else (false, s)

private def decimalRatio (str : String) : Option (Bool × Nat × Nat) := do
  guard (str.utf8ByteSize ≤ 96)
  let (negative, s) := stripSign str
  let (body, exponent) ← match (s.replace "E" "e").splitOn "e" with
    | [body] => some (body, (0 : Int))
    | [body, exp] => do
      let (sign, digits) := stripSign exp
      let e ← digits.toNat?
      guard (e ≤ 500)
      some (body, withSign sign e)
    | _ => none
  let (digits, fractional) ← match body.splitOn "." with
    | [whole] => some (whole, 0)
    | [whole, tail] => some (whole ++ tail, tail.length)
    | _ => none
  let n ← digits.toNat?
  let power := exponent - Int.ofNat fractional
  some (negative, n * 10 ^ power.toNat, 10 ^ (-power).toNat)

/-- Read Clang's decimal spelling of an already rounded FloatingLiteral.
    The spelling of the source literal itself belongs to Clang. -/
def ofDecimal (f : Format) (str : String) : Result Nat :=
  match decimalRatio str with
  | some (negative, n, d) => ofRatio f negative n d
  | none => .error (.unsupported "invalid or out-of-bounds floating literal spelling")

/-- Splitting a valid raw bit pattern into sign, exponent and fraction loses
    no information. This includes both zeros, infinities and NaN payloads. -/
theorem pack_parts (f : Format) (bits : Nat) :
    pack f (parts f bits) = bits := by
  simp only [pack, parts, Nat.div_add_mod]
  unfold signedBits magnitude
  split <;> split <;> simp_all <;> omega

theorem roundEven_exact (q d : Nat) (hd : 0 < d) :
    roundEven (q * d) d = q := by
  simp [roundEven, Nat.mul_div_cancel q hd, Nat.ne_of_lt hd]

theorem roundEven_tie (n d : Nat) (h : 2 * (n % d) = d) :
    roundEven n d % 2 = 0 := by
  simp only [roundEven]
  split <;> omega

/-- The rounded integer is at most half a unit from the exact quotient. -/
theorem roundEven_error (n d : Nat) (hd : 0 < d) :
    2 * n ≤ 2 * (roundEven n d * d) + d ∧ 2 * (roundEven n d * d) ≤ 2 * n + d := by
  have h := Nat.div_add_mod n d
  rw [Nat.mul_comm d] at h
  have r := Nat.mod_lt n hd
  simp only [roundEven]
  split
  · rw [Nat.add_mul, Nat.one_mul]
    omega
  · omega

private theorem rounded_normal (f : Format) (e m : Nat) (lo : f.hidden ≤ m)
    (hi : m < f.hidden * 2) :
    roundedMagnitude f (m * 2 ^ e) 1 = f.hidden * e + m := by
  have pos : 0 < m := Nat.lt_of_lt_of_le (Nat.two_pow_pos f.fracBits) lo
  have hz := Nat.mul_pos pos (Nat.two_pow_pos e)
  have lg : (m * 2 ^ e).log2 = f.fracBits + e := by
    apply (Nat.log2_eq_iff (Nat.ne_of_gt hz)).mpr
    constructor
    · rw [Nat.pow_add]
      exact Nat.mul_le_mul_right _ lo
    · rw [Nat.add_right_comm, Nat.pow_add, Nat.pow_succ]
      exact Nat.mul_lt_mul_of_pos_right hi (Nat.two_pow_pos e)
  simp only [roundedMagnitude, Nat.div_one, lg, Nat.add_sub_cancel_left, Nat.one_mul,
    roundEven_exact m _ (Nat.two_pow_pos e)]

private theorem rounded_subnormal (f : Format) (m : Nat) (hi : m < f.hidden) :
    roundedMagnitude f m 1 = m := by
  have lg : m.log2 ≤ f.fracBits := by
    by_cases hz : m = 0
    · simp [hz]
    · exact Nat.le_of_lt ((Nat.log2_lt hz).mpr hi)
  have he := roundEven_exact m 1 (by decide)
  simp only [Nat.mul_one] at he
  simp [roundedMagnitude, Nat.sub_eq_zero_of_le lg, he]

theorem rounded_units (f : Format) (p : Parts) (h : p.fraction < f.hidden) :
    roundedMagnitude f (p.units f) 1 = f.hidden * p.exponent + p.fraction := by
  cases p with
  | mk s e m =>
    cases e with
    | zero => simpa [Parts.units] using rounded_subnormal f m h
    | succ e =>
      change m < f.hidden at h
      simp only [Parts.units]
      rw [rounded_normal f e _ (by omega) (by omega), Nat.mul_succ]
      omega

theorem encodeUnits_exact (f : Format) (bits : Nat)
    (hfin : magnitude f bits < f.infinity) :
    encodeUnits f (parts f bits).negative ((parts f bits).units f) 1 = .ok bits := by
  have hm : (parts f bits).fraction < f.hidden :=
    Nat.mod_lt _ (Nat.two_pow_pos f.fracBits)
  have h := pack_parts f bits
  simp only [pack, parts, Nat.div_add_mod] at h
  simp only [encodeUnits, rounded_units f _ hm]
  simp [parts, Nat.div_add_mod, hfin, h]

theorem toInt_range (f : Format) (bits : Nat) (lo hi n : Int)
    (h : toInt f bits lo hi = .ok n) : lo ≤ n ∧ n ≤ hi := by
  simp only [toInt] at h
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · cases h
    assumption
  · contradiction

theorem roundEven_scale (n d k : Nat) (hk : 0 < k) :
    roundEven (n * k) (d * k) = roundEven n d := by
  simp only [roundEven, Nat.mul_div_mul_right _ _ hk, Nat.mul_mod_mul_right,
    ← Nat.mul_assoc, Nat.mul_right_cancel_iff hk, gt_iff_lt, Nat.mul_lt_mul_right hk]

/-- Recover every finite encoding, including both signed zeros, from its
    exact sign, numerator and denominator. -/
theorem ofRatio_exact (f : Format) (bits : Nat) (hfin : magnitude f bits < f.infinity) :
    ofRatio f (parts f bits).negative ((parts f bits).units f) f.scale = .ok bits := by
  have hs : 0 < f.scale := Nat.two_pow_pos _
  rw [← encodeUnits_exact f bits hfin]
  unfold ofRatio encodeUnits
  simp only [roundedMagnitude, Nat.mul_div_cancel _ hs, Nat.div_one, Nat.one_mul,
    Nat.mul_comm f.scale (2 ^ _), roundEven_scale _ _ _ hs, Nat.ne_of_gt hs]
  simp

theorem neg_neg (f : Format) (bits : Nat) (h : bits < 2 * f.signMask) :
    (neg f bits >>= neg f) = .ok bits := by
  by_cases low : bits < f.signMask
  · have valid : f.signMask + bits < 2 * f.signMask := by omega
    have high : ¬ f.signMask + bits < f.signMask := by omega
    simp [neg, rawBits, h, signedBits, magnitude, Bind.bind, Except.bind, Pure.pure,
      Except.pure, low, valid, high]
  · have valid : bits - f.signMask < 2 * f.signMask := by omega
    have pos : bits - f.signMask < f.signMask := by omega
    simp [neg, rawBits, h, signedBits, magnitude, Bind.bind, Except.bind, Pure.pure,
      Except.pure, low, valid, pos]
    omega

end Theseus.FP
