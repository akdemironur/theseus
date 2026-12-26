import Theseus.Interface.Queries

namespace ProbeTest
open Theseus.Induction Queries

-- Either side can distinguish 0 from 1. Only the second field can
-- distinguish 0 from 2, and only the first can distinguish 0 from 3.
def p : Problem Nat Nat where
  allowed x := decide (x < 4)
  start := id
  guard _ _ := false
  next _ s := s
  post x s := x == s

def visible : View Nat Nat Nat := fun _ s => s
def ms : List (Measure Nat Nat) :=
  [⟨"a", fun x _ => x % 2⟩, ⟨"b", fun x _ => if x == 3 then 0 else x⟩]
def first := ms.take 1
def start := 0
def outside := 4
def alts := [0,1,2,3,4]
def noAlternatives := [0,4]
cpp_query_bound both for p observing visible from ms at start after 0 on alts fuel 0 limit 32
cpp_query_bound blindSpot for p observing visible from first at start after 0 on alts fuel 0 limit 32
cpp_query_bound tiny for p observing visible from ms at start after 0 on alts fuel 0 limit 1
cpp_query_bound noneSeen for p observing visible from ms at start after 0 on noAlternatives fuel 0 limit 32
cpp_query_bound invalid for p observing visible from ms at outside after 0 on alts fuel 0 limit 32
example (f) (h : Valid p (eval visible ms f)) :
    2 ≤ (reads visible ms f 0 0).length := both f h
example (f) (h : Valid p (eval visible ms f)) :
    Hits [[0,1],[1],[0]] (reads visible ms f 0 0) := both.hits f h
example (f) : ¬ Valid p (eval visible first f) := blindSpot f

-- Exhaust all 128 families of nonempty subsets of three fields. The
-- oracle tries all eight fixed read sets, independently of the recursion.
run_cmd do
  for n in [`ProbeTest.tiny, `ProbeTest.invalid, `ProbeTest.noneSeen] do
    if (← Lean.getEnv).contains n then throwError "unexpected query bound"
  let subset := fun (mask : Nat) => (List.range 3).filter (mask.testBit ·)
  for t in [:128] do
    let family := ((List.range 7).filter (t.testBit ·)).map fun i => subset (i+1)
    let some cover := cover? family 1000 | throwError "budget"
    let hits := fun (xs : List Nat) => family.all fun b => b.any xs.contains
    let opt := (List.range 8).map subset |>.filter hits |>.map List.length |>.min?
    unless hits cover && some cover.length == opt && lower family cover.length &&
        !lower family (cover.length+1) do
      throwError "invalid lower bound {t}"
end ProbeTest
