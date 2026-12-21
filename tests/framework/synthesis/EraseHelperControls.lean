import EraseHelperRun
import ConditionsLoop

/-! Only this downstream comparison imports the original range proof. -/
namespace Theseus.Tests.EraseHelper
open Framework Logic

/-- Replay under congruence. The untouched front of the range is arbitrary. -/
theorem retain (v : Int) (front visits : List Int) :
    front ++ visits.foldl (fun ys _ => v :: ys) [] =
      front ++ List.replicate visits.length v := by
  cpp_aux_replay 1

theorem sameData (xs : List Int) (j : Nat) : image 0 xs j = Erase.erased xs j := by
  rw [image,retain,List.length_reverse,List.length_drop]
  rfl

/-- The old update alone has no exposed fold. Both comparisons retain
    the actual point-update obligation and reuse public index laws. -/
theorem oldStep (xs : List Int) (j : Nat) (h : j+1 ≤ xs.length) :
    (Erase.erased xs (j+1)).set j 0 = Erase.erased xs j := by
  fail_if_success cpp_aux
  rw [← sameData,← sameData]
  exact write 0 xs j h

theorem wrongOrientation :
    [7].foldl (fun ys (_ : Int) => (0 : Int) :: ys) [4] ≠
      [4] ++ List.replicate 1 0 := by decide

theorem spurious :
    ¬ ∀ xs ys : List Int, xs.foldl (fun acc _ => (0 : Int) :: acc) [] =
      List.replicate ys.length 0 := by
  intro bad
  exact (by decide : ([0] : List Int) ≠ []) (bad [7] [])

theorem wrongInduction (xs ys : List Int) (lengths : xs.length ≠ ys.length) :
    xs.foldl (fun acc _ => (0 : Int) :: acc) [] ≠ List.replicate ys.length 0 := by
  fail_if_success
    have sibling : xs.foldl (fun acc _ => (0 : Int) :: acc) [] =
        List.replicate ys.length 0 := by cpp_aux
  fail_if_success
    have whole : (xs ++ xs).foldl (fun acc _ => (0 : Int) :: acc) [] =
        List.replicate (xs ++ xs).length 0 := by cpp_aux_replay 1
  rw [generated]
  intro h
  exact lengths (by simpa using congrArg List.length h)

theorem bounded : Law := by
  intro v xs
  fail_if_success cpp_aux_limited 1 64
  fail_if_success cpp_aux_limited 24 1
  fail_if_success cpp_aux_replay 0
  exact library v xs

private theorem join (v : Int) (xs ys : List Int) :
    ys.foldl (fun acc _ => v :: acc) (xs.foldl (fun acc _ => v :: acc) []) =
      (xs ++ ys).foldl (fun acc _ => v :: acc) [] := List.foldl_append.symm

open Lean Meta Framework.Auxiliary in
run_meta do
  let rules ← rulesFor [``List.foldl_append,``join]
  forallTelescope (← getConstInfo ``join).type fun _ equation => do
    let some (_,_,joined) := equation.eq? | throwError "missing equality"
    let empty := mkApp (mkConst ``List.nil [.zero]) (mkConst ``Int)
    match ← normalize (← mkEq joined empty) rules defaultBounds.rewrites with
    | .success _ => throwError "spurious equality solved"
    | .residual reason used =>
      unless reason == "rewrite cycle" && used == [``List.foldl_append,``join] do
        throwError "unexpected residual {reason}, {used}"
      logInfo m!"detected {reason} after {used}"

theorem witness : OutcomeOf Erase.program (.normal 17) :=
  Library.Execution.witness 400 (by decide +kernel)

theorem exactResult (o : Outcome) : OutcomeOf Erase.program o ↔ o = .normal 17 :=
  ⟨VerifiedMain.only generatedMain,fun eq => eq.symm ▸ witness⟩

#print axioms sameData
#print axioms oldStep
#print axioms wrongOrientation
#print axioms spurious
#print axioms wrongInduction
#print axioms bounded
#print axioms witness
#print axioms exactResult
end Theseus.Tests.EraseHelper
