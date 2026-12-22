import tests.framework.lowering.SymbolicComplete

namespace Theseus.Tests.Lowering.Symbolic
open Framework.Lower Framework.Lower.Entry EntryChecked
open scoped Logic.Guard

/-- A symbolic cut cannot silently choose the other branch. -/
theorem inverted (x : Int) :
    let s := Profile.last [6,14,8,9] (find.entry (findStore (.num x)))
    Profile.flag s ≠ some (boolean (!(0 == x))) := by
  intro s bad
  have exactSlot : Profile.flag s = some (boolean (0 == x)) := by unfold s; guard_eq
  have opposite := Option.some.inj (exactSlot.symm.trans bad)
  cases h : (0 == x) <;> rw [h] at opposite <;> cases opposite

/-- A dense unfiltered lookup predicts 1, excluded for both typed and imported execution. -/
theorem skipped (site : String) :
    let a := findArg ⟨1,0⟩
    let m := findCaller (.num 1)
    Steps program .all 282 (call site a m) (.final (.normal 6)) ∧
    (∀ n, ¬Steps program .all n (call site a m) (.final (.normal 1))) ∧
    (∀ n, ¬FromCall site a m n (.afterBind (.final (.normal 1)))) := by
  have actual := (allFind site 1).results
  have bad : ∀ n, ¬Steps program .all n (call site (findArg ⟨1,0⟩) (findCaller (.num 1)))
      (.final (.normal 1)) := by
    intro n path
    have eq : (1 : Int) = 6 := Outcome.normal.inj ((actual n _).mp path).1
    contradiction
  refine ⟨(actual _ _).mpr ⟨rfl,.inl rfl⟩,bad,?_⟩
  intro n path
  exact bad n (findFromCall rfl (by simp [Flat,findCaller]) path).1

/-- The final addition suffices for every limit in 10..14. Any higher
    limit takes the fallthrough. No common cost can describe both exits. -/
theorem differentCosts (site : String) (x y : Int) (lo : 10 ≤ x) (hi : x ≤ 14) (above : 14 < y) :
    let bound := call site (sumArg x) {}
    let fallback := call site (sumArg y) {}
    Steps program .all 310 bound (.final (.normal 14)) ∧
    Steps program .all 318 fallback (.final (.normal 14)) ∧
    (∀ v, ¬Steps program .all 318 bound (.final v)) ∧
    (∀ v, ¬Steps program .all 310 fallback (.final v)) := by
  have early : accumulate x = (14,309) := by
    unfold accumulate; simp only [decide_eq_true_eq]
    repeat' first | rfl | split | omega
  have late : accumulate y = (14,317) := by
    unfold accumulate; simp only [decide_eq_true_eq]
    repeat' first | rfl | split | omega
  have hit := (allSum site x).results
  have miss := (allSum site y).results
  rw [← crossed,early] at hit
  rw [← crossed,late] at miss
  refine ⟨(hit _ _).mpr ⟨rfl,.inl rfl⟩,(miss _ _).mpr ⟨rfl,.inl rfl⟩,?_,?_⟩
  · intro v path
    have bad : 318 = 310 ∨ 318 = 310 := ((hit _ _).mp path).2
    omega
  · intro v path
    have bad : 310 = 318 ∨ 310 = 318 := ((miss _ _).mp path).2
    omega

#print axioms inverted
#print axioms skipped
#print axioms differentCosts
end Theseus.Tests.Lowering.Symbolic
