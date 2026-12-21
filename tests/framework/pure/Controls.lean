import tests.framework.pure.Certified

/-! Negative tests exercise the checker on literal input in the absence of
the producer. Arithmetic countermodels live only in the formal semantics. -/
namespace Theseus.Tests.PureSites.Trace
open Framework.Pure Framework.Integral Logic Library.Circular

-- Absent evidence, bad premise number (including citing the result),
-- irrelevant evidence, a negative or unused weight, a forged contradiction.
theorem missingLinear : Linear.check queueFacts signedSum (.add .missing (.cite 2)) = false := by decide
theorem absentRow : Linear.check queueFacts signedSum (.cite 3) = false := by decide
theorem emptyContext : Linear.check [] signedSum (.cite 0) = false := by decide
theorem changedGoal : Linear.check queueFacts signedSum turnProof = false := by decide
theorem negativeMultiplier : Linear.check queueFacts signedSum (.mul (-2) (.cite 2)) = false := by decide
theorem zeroMultiplier : Linear.check queueFacts signedSum
    (.add signedProof (.mul 0 (.cite 2))) = false := by decide
theorem wrongContradiction : Linear.check queueFacts signedSum (.close signedSum (.cite 0)) = false := by decide
theorem missingBranch : Linear.check queueFacts signedSum
    (.branch signedSum (.cite 0) .missing) = false := by decide
theorem invalidAlternative : Linear.check queueFacts signedSum
    (.branch signedSum (.cite 0) (.cite 1)) = false := by decide
theorem strongerBound : Linear.check queueFacts ⟨-1,-1,0,2147483646⟩ signedProof = false := by decide
theorem boundCounterexample : ¬ (∀ n h i : Nat, h < n → i ≤ n → n ≤ 1073741824 → h+i ≤ 2147483646) :=
  fun claim => (by decide : ¬(1073741823 + 1073741824 ≤ 2147483646)) <|
    claim 1073741824 1073741823 1073741824 (by decide) (by decide) (by decide)

/-- A valid consequence may still exceed the requested certificate limit. -/
def sum : Nat → Linear
  | 0 => .slack 1
  | n+1 => .add (.slack 1) (sum n)
theorem lastAllowedSum : Linear.check [] (.const 64) (.mul 2 (sum 31)) = true := by decide
theorem oversizedSum : Linear.check [] (.const 33) (sum 32) = false := by decide
theorem redundantScale : Linear.check queueFacts signedSum (.mul 1 signedProof) = false := by decide
theorem redundantSlack : Linear.check [.const 0] (.const 3) (.add (.cite 0) (.slack 3)) = false := by decide

-- No rewrite without the matching equality. No 32-bit erasure in the
-- 64-bit domain and no silent chain when the middle endpoints differ.
theorem absentHypothesis : Modular.check .w32 [] (incrementLeft,.lit (-2147483648)) wrap = false := by decide
theorem changedHypothesis : Modular.check .w32 [(.x,.lit 2147483648)] (incrementLeft,.lit (-2147483648))
    wrap = false := by decide
theorem missingChain : Modular.check .w32 [] (incrementLeft,plusOne) (.chain regular .missing) = false :=
  by decide
theorem changedWidth : Modular.check .w64 [] (incrementLeft,plusOne) regular = false := by decide
theorem changedOperand : Modular.check .w32 [] offsetEdge regular = false := by decide
theorem redundantChain : Modular.check .w32 [] (incrementLeft,plusOne)
    (.chain regular (.same plusOne)) = false := by decide
theorem disconnectedChain : Modular.check .w32 [] (.x,.z) (.chain (.same .x) (.same .z)) = false := by decide
theorem incongruentLiterals : Modular.check .w32 [] (.lit 2147483648,.lit 0)
    (.literal 2147483648 0) = false := by decide
theorem falseMaxFact : ¬ Equalities ⟨0,0,0⟩ atMax := by
  simp [Equalities,atMax,plusOne,Term.eval]

-- Exact model counterexamples. Congruence by itself does not prove a
-- narrowing result and representability of the result cannot rescue a
-- signed computation that overflows before the cast.
theorem narrowingSubtraction : Width.i32.image (Width.u64.result (Width.u64.image 2147483647 -
    Width.u64.image (-1))) ≠ 2147483647 - (-1) := by decide
theorem narrowingAddition : Width.i32.image (Width.u32.result (Width.u32.image 2147483647 + 1)) ≠
    2147483647 + 1 := by decide
theorem signedOverflow : integerOp .long "+" 9223372036854775807 1 =
    .error (.ub "signed integer overflow") := rfl
theorem zeroDivisor : integerOp .int "%" 3 0 = .error (.ub "division or remainder by zero") := rfl
theorem missingWrap : slot 3 2 1 ≠ 2+1 := by decide
theorem doubleTurn : slot 3 2 5 ≠ 2+5-3 := by decide
theorem zeroCapacity : ¬ IndexVC 0 0 0 := fun bad => Nat.not_lt_zero _ bad.live
theorem signedDifference : integerOp .int "-" 0 1 = .ok (.num (-1)) := rfl
theorem truncatedDifference : ((↑((0:Nat)-1)) : Int) ≠ (0:Int)-1 := by decide

end Theseus.Tests.PureSites.Trace
