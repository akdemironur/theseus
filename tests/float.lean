import Theseus.FloatLaws

open Theseus.FP

#print axioms pack_parts
#print axioms roundEven_exact
#print axioms roundEven_tie
#print axioms roundEven_error
#print axioms roundEven_scale
#print axioms rounded_units
#print axioms encodeUnits_exact
#print axioms ofRatio_exact
#print axioms neg_neg
#print axioms toInt_range

namespace FloatTests

def expect [BEq α] (v : α) (r : Result α) : Bool := r.toOption == some v

def ub (r : Result α) : Bool :=
  match r with
  | .error (.ub _) => true
  | _ => false

def unsupported (r : Result α) : Bool :=
  match r with
  | .error (.unsupported _) => true
  | _ => false

-- Raw encodings, including signed subnormals, infinities and both kinds of NaN.
#guard parts .binary32 0xbf800000 == ⟨true, 127, 0⟩
#guard parts .binary64 0x4008000000000000 == ⟨false, 1024, 2^51⟩
#guard classify .binary32 0x80000000 == .zero
#guard classify .binary32 0x807fffff == .subnormal
#guard classify .binary32 0x00800000 == .normal
#guard classify .binary32 0x7f7fffff == .normal
#guard classify .binary32 0xff800000 == .infinity
#guard classify .binary32 0x7f800001 == .signalingNaN
#guard classify .binary32 0xffc00000 == .quietNaN
#guard classify .binary32 0x100000000 == .invalid
#guard classify .binary64 0x8000000000000001 == .subnormal
#guard classify .binary64 0x0010000000000000 == .normal
#guard classify .binary64 0x7fefffffffffffff == .normal
#guard classify .binary64 0x7ff0000000000000 == .infinity
#guard classify .binary64 0xfff7ffffffffffff == .signalingNaN
#guard classify .binary64 0x7ff8000000000031 == .quietNaN
#guard expect 0xffffffff (rawBits .binary32 0xffffffff)
#guard unsupported (rawBits .binary32 (2^32))
#guard unsupported (rawBits .binary64 (2^64))
#guard expect 0x80000000 (neg .binary32 0)
#guard expect 0 (neg .binary64 0x8000000000000000)
#guard expect 0xfff800000000cafe (neg .binary64 0x7ff800000000cafe)

-- Decimal spellings emitted by Clang, including the two finite extremes.
#guard expect 0x3dcccccd (ofDecimal .binary32 "0.100000001")
#guard expect 0x3fb999999999999a (ofDecimal .binary64 "0.10000000000000001")
#guard expect 0x3e801b2b29a4692b (ofDecimal .binary64 "1.2E-7")
#guard expect 0x80000000 (ofDecimal .binary32 "-0")
#guard expect 0x7f7fffff (ofDecimal .binary32 "3.40282347E+38")
#guard expect 1 (ofDecimal .binary32 "1.40129846E-45")
#guard expect 0x7fefffffffffffff (ofDecimal .binary64 "1.7976931348623157E+308")
#guard expect 1 (ofDecimal .binary64 "4.9406564584124654E-324")
#guard expect 0x3f800001 (ofDecimal .binary32 "1.000000059604644775390626")
#guard unsupported (ofDecimal .binary64 "1E+501")
#guard unsupported (ofDecimal .binary64 "0.1.2")
#guard unsupported (ofDecimal .binary64 "1e")
#guard unsupported (ofDecimal .binary64 "0x1p0")
#guard unsupported (ofDecimal .binary64 "NaN")
#guard unsupported (ofDecimal .binary64 (String.ofList (List.replicate 97 '1')))
#guard unsupported (ofRatio .binary32 false 1 0)

-- Ties round to even, including carry into the next exponent.
#guard roundEven 1 2 == 0
#guard roundEven 3 2 == 2
#guard roundEven 5 2 == 2
#guard roundEven 7 2 == 4
#guard expect 0x4b800000 (ofInt .binary32 (2^24 + 1))
#guard expect 0x4b800002 (ofInt .binary32 (2^24 + 3))
#guard expect 0xcb800002 (ofInt .binary32 (-(2^24 + 3)))
#guard expect 0x4340000000000000 (ofInt .binary64 (2^53 + 1))
#guard expect 0x4340000000000002 (ofInt .binary64 (2^53 + 3))
#guard expect 0x43f0000000000000 (ofInt .binary64 (2^64 - 1))
#guard expect 0x40000000 (ofRatio .binary32 false (2^25 - 1) (2^24))
#guard expect 0x00800000 (ofRatio .binary32 false (2^24 - 1) (2^150))
#guard expect 0x80000000 (ofRatio .binary32 true 1 (2^150))
#guard expect 0x8000000000000002 (ofRatio .binary64 true 3 (2^1075))
#guard expect 0x3f800000 (convert .binary64 .binary32 0x3ff0000010000000)
#guard expect 0x3f800002 (convert .binary64 .binary32 0x3ff0000030000000)
#guard expect 0x36a0000000000000 (convert .binary32 .binary64 1)
#guard expect 0x3810000000000000 (convert .binary32 .binary64 0x00800000)
#guard expect 0x8000000000000000 (convert .binary32 .binary64 0x80000000)
#guard expect 0xff800000 (convert .binary64 .binary32 0xfff0000000000000)
#guard unsupported (convert .binary64 .binary32 0x7fefffffffffffff)
#guard unsupported (convert .binary32 .binary64 0x7fc00001)

-- Conversion truncates first. A negative fraction can become unsigned zero.
#guard expect 0 (toInt .binary64 0xbfe8000000000000 0 (2^32-1))
#guard expect (2^31-1) (toInt .binary64 0x41dfffffffffffff (-(2^31)) (2^31-1))
#guard expect (-(2^31)) (toInt .binary64 0xc1e00000001fffff (-(2^31)) (2^31-1))
#guard expect (2^32-1) (toInt .binary64 0x41effffffff00000 0 (2^32-1))
#guard expect (2^64-2048) (toInt .binary64 0x43efffffffffffff 0 (2^64-1))
#guard ub (toInt .binary32 0xbf800000 0 (2^32-1))
#guard ub (toInt .binary32 0x4f000000 (-(2^31)) (2^31-1))
#guard ub (toInt .binary64 0x43e0000000000000 (-(2^63)) (2^63-1))
#guard ub (toInt .binary64 0x43f0000000000000 0 (2^64-1))
#guard ub (toInt .binary32 0x7f800000 0 (2^32-1))
#guard ub (toInt .binary64 0x7ff8000000000001 0 (2^64-1))
#guard unsupported (toInt .binary32 (2^1000) 0 42)

-- Round only at the end of each primitive operation. Multiplication and
-- division preserve the sign of underflow to zero.
#guard expect 0 (arith .binary32 "+" 0x3f800000 0xbf800000)
#guard expect 0 (arith .binary32 "+" 0x80000000 0)
#guard expect 0x80000000 (arith .binary32 "+" 0x80000000 0x80000000)
#guard expect 0x80000000 (arith .binary32 "-" 0x80000000 0)
#guard expect 0 (arith .binary32 "-" 0x80000000 0x80000000)
#guard expect 0x3f800000 (arith .binary32 "+" 0x3f800000 0x33800000)
#guard expect 0x3f800002 (arith .binary32 "+" 0x3f800001 0x33800000)
#guard expect 0x00800000 (arith .binary32 "+" 0x007fffff 1)
#guard expect 1 (arith .binary64 "-" 0x0010000000000000 0x000fffffffffffff)
#guard expect 0x3eaaaaab (arith .binary32 "/" 0x3f800000 0x40400000)
#guard expect 0x3fd5555555555555 (arith .binary64 "/" 0x3ff0000000000000 0x4008000000000000)
#guard expect 0x80000000 (arith .binary32 "*" 1 0xbf000000)
#guard expect 0x8000000000000000 (arith .binary64 "/" 1 0xc000000000000000)
#guard expect 0x8000000000000002 (arith .binary64 "*" 3 0xbfe0000000000000)
#guard expect 0x7f7fffff (arith .binary32 "*" 0x7f7fffff 0x3f800000)
#guard ub (arith .binary32 "/" 0x3f800000 0x80000000)
#guard ub (arith .binary64 "/" 0 0)
#guard unsupported (arith .binary32 "*" 0x7f7fffff 0x40000000)
#guard unsupported (arith .binary32 "+" 0x7f7fffff 1)
#guard unsupported (arith .binary64 "-" 0x7ff0000000000000 0)
#guard unsupported (arith .binary64 "*" 0x7ff8000000000000 0)
#guard unsupported (arith .binary32 "%" 0 1)

-- The two zeros compare equal, infinities order beyond all finite values,
-- and an unordered comparison succeeds only for !=.
#guard expect false (truth .binary32 0x80000000)
#guard expect true (truth .binary64 1)
#guard expect true (truth .binary32 0x7fc00000)
#guard expect true (cmp .binary32 "==" 0x80000000 0)
#guard expect false (cmp .binary32 "<" 0x80000000 0)
#guard expect true (cmp .binary64 "<=" 0 0x8000000000000000)
#guard expect true (cmp .binary32 "<" 0xff800000 0xff7fffff)
#guard expect true (cmp .binary64 ">" 0x7ff0000000000000 0x7fefffffffffffff)
#guard expect true (cmp .binary64 ">=" 0xbff0000000000000 0xbff0000000000001)
#guard expect true (cmp .binary32 "!=" 0x7fc00000 0x7fc00000)
#guard expect false (cmp .binary32 "==" 0x7fc00000 0x7fc00000)
#guard expect false (cmp .binary64 "<" 0x7ff8000000000001 0)
#guard expect false (cmp .binary64 "<=" 0x7ff8000000000001 0)
#guard expect false (cmp .binary64 ">" 0 0xfff8000000000001)
#guard expect false (cmp .binary64 ">=" 0 0xfff8000000000001)
#guard unsupported (cmp .binary64 "<=>" 0 0)

end FloatTests
