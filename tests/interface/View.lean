import Theseus.Interface.View

namespace ViewTest
open Theseus.Induction

-- Only 0 is reachable. The path uses two different transfers:
-- 0 ≡ 1 → 2 ≡ 3 (bad). Neither equality is forbidden individually.
def maze : Problem Bool Nat where
  allowed := id
  start _ := 0
  guard _ s := s == 1
  next _ s := s+1
  post _ s := s != 3

def coarse : View Bool Nat Nat := fun _ s => s / 2
def fine : View Bool Nat Nat := fun _ s => s
def rows := [(false,3), (true,0), (true,3), (true,1)]
cpp_check_view needsSplit for maze observing coarse on rows
cpp_check_view fineMiss for maze observing fine on rows
example (j) (ok : Valid maze j) : ¬ Visible coarse j := needsSplit j ok
example (j) (ok : Valid maze j) : separates maze j true 0 [(true,1),(true,3)] :=
  needsSplit.separate j ok

example : Valid maze (fun _ s => s == 0) := by
  constructor
  · intros; rfl
  · simp [maze]
  · simp [maze]

example : Valid maze (fun _ s => decide (s ≤ 2)) := by
  constructor
  · intros; rfl
  · simp [maze]; omega
  · simp [maze]; omega

-- The collapsed view also permits a spurious shortcut to the bad state.
-- The command must prefer the real two-edge refutation.
def broken : Problem Bool Nat := { maze with start := fun _ => 1, next := fun _ _ => 3 }
def constant : View Bool Nat Bool := fun _ _ => true
cpp_check_view oneSwitch for maze observing constant on rows
example (j) (ok : Valid maze j) : j true 0 = true ∧ j true 3 = false := oneSwitch.pair j ok
cpp_check_view unsoundModel for broken observing constant on rows
example (j) : ¬ Valid broken j := unsoundModel j

def cycle : Problem Bool Nat := { maze with next := fun _ _ => 1 }
cpp_check_view cycleMiss for cycle observing coarse on rows

-- Both actual runs exit successfully. Only the cross-run continuation
-- from (true,1) reaches (true,2), where a predicate must reject the head.
def diverge : Problem Bool Nat where
  allowed _ := true
  start x := if x then 0 else 1
  guard _ s := s == 1
  next x _ := if x then 2 else 0
  post _ s := s != 2

def mixed := crossRuns diverge [false,true] 1
cpp_check_view spliced for diverge observing fine on mixed
example (j) (ok : Valid diverge j) : j false 1 = true ∧ j true 1 = false := spliced.pair j ok
example : crossRuns maze [false,true] 4 = [(true,0)] := by decide +kernel
example : crossRuns cycle [true] 4 = [(true,0)] := by decide +kernel
example : traceFrom cycle true 1 2 = [1,1,1] := by decide +kernel
example : (true,2) ∉ crossRuns diverge [false,true] 0 := by decide +kernel
run_cmd do
  for n in [`ViewTest.fineMiss, `ViewTest.cycleMiss, `ViewTest.unsoundModel.separate] do
    if (← Lean.getEnv).contains n then throwError "unexpected theorem {n}"

end ViewTest

namespace Differential
open Theseus.Induction

-- Exhaustively truth-table the observation predicates on small, closed
-- graphs. The oracle does not use paths, reachability or the search code.
private def digits (n i : Nat) := n / 3^i % 3
private def edge (n i : Nat) := n / 5^i % 5
private def instanceOf (root code : Nat) : Problem Bool Nat where
  allowed := id
  start _ := root
  guard _ i := decide (edge code i < 3)
  next _ i := edge code i
  post _ i := edge code i == 3

private def feasible (p : Problem Bool Nat) (view : View Bool Nat Nat) : Bool :=
  (List.range 8).any fun mask =>
    let accepts := fun i => mask.testBit (view true i)
    accepts (p.start true) && [0,1,2].all fun i =>
      !accepts i || if p.guard true i then accepts (p.next true i) else p.post true i

set_option maxHeartbeats 10000000 in
run_cmd do
  let points := #[(true,0),(true,1),(true,2),(true,2),(false,2)]
  for root in [:3] do
    for code in [:125] do
      let p := instanceOf root code
      for id in [:27] do
        let v := fun (_ : Bool) (i : Nat) => digits id i
        let r := searchView p v points
        unless r.path.isNone == feasible p v && r.inspected ≤ 3 && r.bucketReads ≤ 3 do
          throwError "search disagrees with truth table at {root}, {code}, {id}"
        if let some path := r.path then
          let walk := path.edges.map fun i => points[i]!
          unless blocked p v points[path.origin]!.1 walk do throwError "bad view certificate"
          unless (r.transfers == 0) == !feasible p (fun _ i => i) do
            throwError "wrong diagnosis for exact path"

end Differential
