import Theseus.Framework.CountObservation

/-! Replay the count continuation on all small buffers, including
    repetitions and signed extrema. Five instructions per cell follow
    the initial drop and push. The finish step consumes one more. -/
open Theseus Framework.Buffer.Mutable.Concrete

private def observe (xs : List Int) (needle : Int) (v : Value) (fuel : Nat) : Option Int :=
  observedInt (Theseus.run {funcs := []} fuel (.live (countCode base xs.length needle) [v] (caller xs)))

example : observe [] 0 .unit 3 = some 0 := by decide +kernel
example : observe [0,1,0,0] 0 (.num 2) 23 = some 3 := by decide +kernel
example : observe [0,1,0,0] 0 (.num 2) 22 = none := by decide +kernel
example : observe [-2147483648,0,2147483647,-2147483648] (-2147483648) .unit 23 = some 2 :=
  by decide +kernel
example : observe [-2147483648,0,2147483647,-2147483648] 2147483647 (.num 22) 23 = some 1 :=
  by decide +kernel
example : observe [0,0] 1 (.num 1) 13 = some 0 := by decide +kernel

def main : IO Unit := do
  let values : List Int := [-2147483648,-1,0,1,2147483647]
  let mut lists : List (List Int) := [[]]
  let mut checked := 0
  for _ in [:6] do
    for xs in lists do
      for needle in values do
        let fuel := 5 * xs.length + 3
        let got := observe xs needle .unit fuel
        unless got == some (xs.count needle) do
          throw (IO.userError s!"Unexpected count of {needle} in {xs}, got {got}")
        unless (observe xs needle (.num 5) (fuel-1)).isNone do
          throw (IO.userError s!"Premature count of {needle} in {xs}")
        checked := checked + 1
    lists := lists.flatMap fun xs => values.map (· :: xs)
  IO.println s!"{checked} counts and {checked} insufficient budgets checked"
