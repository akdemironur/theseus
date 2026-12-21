import RecurrenceCases

/-! Direct induction on each typed pair and independent mutation checks.
All overflow examples are equations in the Theseus model. -/
namespace Theseus.Tests.RecurrenceControls
open Framework.Recurrence Logic RecurrenceCases

theorem directSeries (k : Nat) :
    let u := series.pair.run RecurrenceCases.zero k
    u.x = 2*k ∧ u.y = 3*(k : Int)*k - 2*k := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    let u := series.pair.run RecurrenceCases.zero k
    change u.x = 2*k ∧ u.y = 3*(k : Int)*k - 2*k at ih
    change u.x + 2 = 2*(↑(k+1 : Nat) : Int) ∧
      u.y + (3*u.x+1) = 3*(↑(k+1 : Nat) : Int)*↑(k+1 : Nat) - 2*↑(k+1 : Nat)
    rw [Int.natCast_succ]
    grind

theorem directChecksum (k : Nat) :
    let u := checksum.pair.run RecurrenceCases.zero k
    u.x = k ∧ 2*u.y = (k : Int)*(k+1) := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    let u := checksum.pair.run RecurrenceCases.zero k
    change u.x = k ∧ 2*u.y = (k : Int)*(k+1) at ih
    change u.x + 1 = ↑(k+1 : Nat) ∧
      2*(u.y + (1*(u.x+1)+0)) = (↑(k+1 : Nat) : Int)*(↑(k+1 : Nat)+1)
    rw [Int.natCast_succ]
    grind

theorem wrongOrder :
    ({series.pair with timing := .updated}.step RecurrenceCases.zero).y ≠
      (series.pair.step RecurrenceCases.zero).y ∧
    ({checksum.pair with timing := .old}.step RecurrenceCases.zero).y ≠
      (checksum.pair.step RecurrenceCases.zero).y := by
  change (7 : Int) ≠ 1 ∧ (0 : Int) ≠ 1
  decide

theorem staleStride :
    ¬ series.pair.Closed RecurrenceCases.zero 1
      ({series.pair with d := 1}.step RecurrenceCases.zero) := by
  intro h
  have he := (seriesFormula h).1
  change (1 : Int) = 2 * 1 at he
  omega

theorem missingProgress :
    {series with pair := {series.pair with d := 0}}.rank =
      .error [series.pair.stride,"nonpositive stride"] := rfl

theorem capture :
    recognize {checksum.pair with x := checksum.pair.y}.count checksum.pair.accumulate =
      .error [checksum.pair.read,"read of another binder",checksum.pair.x,checksum.pair.y] ∧
    recognize checksum.pair.count {checksum.pair with y := checksum.pair.x}.accumulate =
      .error [checksum.pair.add,"repeated target",checksum.pair.x] :=
  ⟨rfl,rfl⟩

/-- The mathematical update fits in both slots. The actual first
multiply is undefined on this input outside the proved series domain. -/
theorem unsafeIntermediate :
    let u : Point := ⟨715827883,-3⟩
    Fits (series.pair.step u).x ∧ Fits (series.pair.step u).y ∧
      ¬ series.pair.Safe u ∧
      integerOp .int "*" 3 u.x = .error (.ub "signed integer overflow") := by
  refine ⟨?_,?_,?_,rfl⟩
  · change Fits 715827885; unfold Fits; decide
  · change Fits 2147483647; unfold Fits; decide
  · intro h
    have bad : Fits 2147483649 := h.rhs.2.2.1
    unfold Fits at bad; omega

/-- Use the uniqueness proof to locate a concrete boundary point on
the actual recurrence without expanding 65,535 recursive applications. -/
theorem lastSafe :
    checksum.pair.run RecurrenceCases.zero 65535 = ⟨65535,2147450880⟩ ∧
    Fits 2147450880 ∧ ¬ Fits (65535*65536) := by
  refine ⟨checksum.pair.unique (checksum.pair.closed _ _) ⟨rfl,rfl⟩,?_⟩
  unfold Fits; decide

theorem tooLarge :
    let u := checksum.pair.run RecurrenceCases.zero 65535
    Fits (u.x+1) ∧ ¬ checksum.pair.Safe u ∧
      integerOp .int "+" u.y (u.x+1) = .error (.ub "signed integer overflow") := by
  rw [lastSafe.1]
  refine ⟨?_,?_,rfl⟩
  · unfold Fits; decide
  · intro h
    have bad : Fits 2147516416 := h.total
    unfold Fits at bad; omega

theorem noUnboundedEncoding (base : Nat) :
    ¬ pairRank base 0 base < pairRank base 1 0 := by simp [pairRank]

theorem boundedEncoding (high low : Nat) (next : Nat) (bound : next < 65536) :
    pairRank 65536 high next < pairRank 65536 (high+1) low :=
  pairDrop bound (.inl (Nat.lt_succ_self _))

theorem aliasRejected {h : Slots} {m : Memory} {u : Point} (same : h.counter = h.total) :
    ¬ h.Live checksum.pair u m := fun live => live.different same

#print axioms tooLarge
end Theseus.Tests.RecurrenceControls
