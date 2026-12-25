import Theseus.Interface.Search

open Theseus Theseus.Interface

private def empty : Program := {funcs := []}
private def test : Test := ⟨.live [.push (.num 9)] [] {}, 9⟩

example : Claim empty [test] := verified (fuel := 2) (arity := 0) (by decide +kernel)
example : verify empty [test] 0 1 = false := by decide +kernel
example : (scan empty test 0 1 4).cuts = ["depth"] := by decide +kernel
example : (scan empty test 0 2 2).cuts = ["nodes"] := by decide +kernel
example : (scan empty test 0 2 3).leaves = 1 := by decide +kernel

private def bad := { test with expected := 8 }
example : ¬ Claim empty [bad] :=
  (counterexample (p := empty) (qs := [bad]) (idx := 0) (arity := 0)
    (path := [0,0]) (o := .normal 9) (by decide +kernel)).2

-- Neither a forged step nor a real trace paired with the wrong answer passes.
example : disproves empty [bad] 0 0 [0,1] (.normal 9) = false := by decide +kernel
example : disproves empty [bad] 0 0 [0,0] (.normal 7) = false := by decide +kernel
example : disproves empty [bad] 0 1 [0,0] (.normal 9) = false := by decide +kernel
example : wrong 0 (.fault (.unsupported "model gap")) = false := rfl
example : wrong 0 (.fault (.ub "invalid")) = true := rfl

#print axioms Theseus.Interface.verified
#print axioms Theseus.Interface.counterexample
