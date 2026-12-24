import Theseus.Float

namespace Theseus.FP

def pack (f : Format) (p : Parts) : Nat :=
  signedBits f p.negative (f.hidden * p.exponent + p.fraction)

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
