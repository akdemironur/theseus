import Theseus.Terminal.Query
import Theseus.Terminal.Refutation

namespace Theseus.Terminal.QueryBridge

private def original := include_str "../../examples/terminal/readings/Reviewed.lean"

private def testRoundTrip (xs : List Int) (key expected observed : Int)
    (source : String := original) (signed : Bool := false) : Bool :=
  let stmt := (refutation? source "reviewed" xs key expected observed signed).getD ""
  let read := fun s => witness? source "reviewed" s signed
  read stmt == some (xs, key, expected, observed) &&
  witness? source "reviewed" stmt (!signed) == none &&
  witness? source "another" stmt signed == none &&
  read (stmt.replace "¬ Expected p" "True") == none &&
  read (stmt.replace "observedValue : Int" "observedValue : Nat") == none &&
  read (stmt ++ "\n") == none

#guard testRoundTrip [] (-7) 0 1
#guard testRoundTrip [-3, 0, 1] 1 2 (-1)
#guard testRoundTrip (List.replicate 16 (-2147483648)) 2147483647 0 16
#guard witness? original "reviewed" original == none
#guard witness? original "reviewed" ((refutation? original "reviewed" [0] 0 1 1).getD "") == none
#guard witness? original "reviewed" ((refutation? original "reviewed" [2147483648] 0 0 1).getD "") == none
#guard refutation? original "reviewed" [0] 0 (-1) 1 == none
#guard refutation? original "reviewed" [0] 0 2 1 == none

-- The sample retains a logical key. Only the pointer and length are
-- pushed onto the C++ stack, in the reviewed declaration order.
private def unkeyedRoundTrip (values : String) : Bool := Id.run do
  let source := Query.renderSpec ⟨.filtered .count [⟨.lt, .literal 0⟩], []⟩ 4 values
  let some query := Query.reviewed? source | return false
  let some stmt := refutation? source "reviewed" [-1, 5] 17 1 0 (keyed := false) | return false
  let changed := stmt.replace "symbol [0, 1]" "symbol [0, 1, 2]"
  let replay := Refutation.proof 200 (keyed := false)
  return source.contains s!"(xs : List Int) (_ : Int) : Stack := [{values}]" &&
    source.contains "callReady m a xs key [0, 1] stack []" &&
    [query.proof, stmt, replay].all (fun text =>
      text.contains "symbol [0, 1]" && !text.contains "[0, 1, 2]") &&
    witness? source "reviewed" stmt (keyed := false) == some ([-1, 5], 17, 1, 0) &&
    witness? source "reviewed" changed (keyed := false) == none &&
    witness? source "reviewed" stmt == none &&
    refutation? source "reviewed" [-1, 5] 17 1 0 == none

#guard unkeyedRoundTrip ".ptr a, .num xs.length"
#guard unkeyedRoundTrip ".num xs.length, .ptr a"
#guard refutation? original "reviewed" [] 0 0 1 (keyed := false) == none

-- A valid two-argument layout cannot erase a predicate's dependency on the key.
#guard !Query.generatedSpec (Query.renderSpec ⟨.named .equal, []⟩ 4 ".ptr a, .num xs.length")
#guard !Query.generatedSpec (Query.renderSpec ⟨.indexWhere [⟨.lt, .key⟩], []⟩ 3 ".num xs.length, .ptr a")
#guard !Query.generatedSpec (Query.renderSpec ⟨.countWhere [⟨.lt, .literal 0⟩], []⟩ 3 ".ptr a, .ptr a")

private def withoutSeed :=
  Query.renderSpec ⟨.unseeded .minimum, []⟩ 4 ".ptr a, .num xs.length"

private def minimumStatement (xs : List Int) (expected : Int) :=
  refutation? withoutSeed "min" xs 0 expected 3 true (keyed := false) (unseeded := some .minimum)

#guard minimumStatement [] 0 == none
#guard minimumStatement [4, 7] 0 == none
#guard minimumStatement [4, 7] 7 == none
#guard witness? withoutSeed "min" ((minimumStatement [4, 7] 4).getD "") true
  (keyed := false) (unseeded := some .minimum) == some ([4, 7], 0, 4, 3)

-- The optimum may be absent from the input. Replay must still recover
-- it exactly and reject both an unsafe scan and an excluded empty input.
private def intervalStatement (kind : Query.Extremum) (nonempty : Bool)
    (xs : List Int) (expected observed : Int) : Bool := Id.run do
  let source := Query.renderSpec ⟨.subarray kind nonempty, []⟩ 5 ".num xs.length, .ptr a"
  let mode := some (kind, nonempty)
  let some stmt := refutation? source "interval" xs 0 expected observed true
    (keyed := false) (subarray := mode) | return false
  let read := fun s => witness? source "interval" s true (keyed := false) (subarray := mode)
  return read stmt == some (xs, 0, expected, observed) &&
    (read (stmt.replace s!"expectedValue : Int := {expected}" "expectedValue : Int := 0")).isNone

#guard intervalStatement .maximum false [3,4] 7 4
#guard intervalStatement .minimum true [-3,-4] (-7) (-4)
#guard !intervalStatement .maximum false [3,4] 3 4
#guard !intervalStatement .minimum true [] 0 1
#guard !intervalStatement .maximum false [-2147483648,2147483647,1] 2147483647 0
#guard !intervalStatement .minimum true [2147483647,-2147483648,-1] (-2147483648) 0

private def windowSpec := Query.renderSpec ⟨.window .maximum, []⟩ 6 ".ptr a, .num xs.length, .num key"

private def peakStatement (xs : List Int) (width expected observed : Int) :=
  refutation? windowSpec "peak" xs width expected observed true (window := some .maximum)

-- Overflow while filling the buffer or evicting a value excludes the
-- input, even when the mathematical answer is representable.
#guard peakStatement [2147483647,1] 3 0 1 == none
#guard peakStatement [-1,2147483647,1,-1] 3 2147483647 0 == none
#guard peakStatement [1] 0 0 1 == none
#guard peakStatement [2,-3,1] 2 0 (-2) == none
#guard witness? windowSpec "peak" ((peakStatement [2,-3,1] 2 (-1) (-2)).getD "") true
    (window := some .maximum) == some ([2,-3,1],2,-1,-2)
#guard witness? windowSpec "peak" ((peakStatement [2,-3,1] 2 (-1) (-2)).getD "") true
    (window := some .minimum) == none
#guard !Query.generatedSpec (Query.renderSpec ⟨.window .maximum, []⟩ 6 ".ptr a, .num xs.length")

private def firstPeak := Query.WindowMode.index ⟨.maximum, false⟩
private def indexPeak := Query.renderSpec ⟨.window firstPeak, []⟩ 7 ".ptr a, .num xs.length, .num key"

private def peakStart (xs : List Int) (width expected observed : Int) :=
  refutation? indexPeak "first" xs width expected observed true (window := some firstPeak)

#guard (peakStart [] 1 (-1) 0).isSome
#guard (peakStart [1] 2 0 1).isNone
#guard (peakStart [1] 0 (-1) 0).isNone
#guard (peakStart [2147483647,1] 3 (-1) 0).isNone
#guard (peakStart [0,4,0] 2 1 0).isNone
#guard witness? indexPeak "first" ((peakStart [0,4,0] 2 0 1).getD "") true
    (window := some firstPeak) == some ([0,4,0],2,0,1)
#guard witness? indexPeak "first" ((peakStart [0,4,0] 2 0 1).getD "") true
    (window := some (.index ⟨.maximum,true⟩)) == none
#guard (proof true (window := some firstPeak)).contains "theorem Audit.empty : ReturnsOn [] 1 (-1)"

private def rise := Query.renderSpec ⟨.excursion .rise, []⟩ 6 ".num key, .ptr a, .num xs.length"

private def riseStatement (xs : List Int) (key expected observed : Int) :=
  refutation? rise "rise" xs key expected observed true (excursion := some .rise)

#guard riseStatement [2147483647] (-1) 2147483647 0 == none
#guard riseStatement [8,2,6,11] 10 11 5 == none
#guard witness? rise "rise" ((riseStatement [2,6,11] 10 9 5).getD "") true
    (excursion := some .rise) == some ([2,6,11],10,9,5)
#guard witness? rise "rise" ((riseStatement [2,6,11] 10 9 5).getD "") true
    (excursion := some .drop) == none

private def folded (op : String) : String :=
  s!"def objective (xs : List Int) (key : Int) : Int := xs.foldl {op} key\n" ++
    spec 5 ".ptr a, .num xs.length, .num key" ++ "\nend App\n"

#guard testRoundTrip [] (-7) (-7) 0 (folded "max") true
#guard testRoundTrip [-8, -3] (-5) (-3) (-8) (folded "max") true
#guard testRoundTrip [-2147483648, 0] 1 (-2147483648) 1 (folded "min") true
#guard testRoundTrip [-1, 0] 2147483647 2147483647 0 (folded "max") true
#guard refutation? (folded "min") "reviewed" [] (-2147483649) (-2147483649) 0 true == none

private def minimum :=
  (refutation? (folded "min") "reviewed" [-5, 7] 2 (-5) 2 true).getD ""

private def tampered (fromText toText : String) : Bool :=
  witness? (folded "min") "reviewed" (minimum.replace fromText toText) true == none

#guard minimum.contains "def expectedValue : Int := -5"
#guard tampered "foldl min" "foldl max"
#guard tampered "expectedValue : Int" "expectedValue : Nat"
#guard tampered "expectedValue : Int := -5" "expectedValue : Int := -4"
#guard tampered "expectedValue : Int := -5" "expectedValue : Int := -05"
#guard tampered "observedValue : Int := 2" "observedValue : Int := -5"
#guard tampered "-5" "-2147483649"

private def summed := folded "(· + ·)"
private def sumMismatch :=
  (refutation? summed "reviewed" [2,3] 2 7 3 true (some .sum)).getD ""

#guard witness? summed "reviewed" sumMismatch true (some .sum) == some ([2,3], 2, 7, 3)
#guard witness? summed "reviewed" sumMismatch true == none
#guard witness? summed "reviewed"
  (sumMismatch.replace "expectedValue : Int := 7" "expectedValue : Int := 2") true (some .sum) == none
#guard refutation? summed "reviewed" [1,-1] 2147483647 2147483647 0 true (some .sum) == none
#guard refutation? summed "reviewed" [-1,1] (-2147483648) (-2147483648) 0 true (some .sum) == none
#guard seededSum? [-1,1] 2147483647 == some 2147483647
#guard seededSum? [1,-1] (-2147483648) == some (-2147483648)
#guard seededSum? [2147483648] (-1) == none
#guard seededSum? [] (-2147483649) == none

-- The highest intermediate balance need not be the final sum or one
-- of the adjustments. A later cancellation cannot undo an overflow.
private def peak := Query.renderSpec ⟨.arithmetic .balanceMax, []⟩ 6 ".ptr a, .num xs.length, .num key"
private def peakStmt := (refutation? peak "review" [5,-4] (-2) 3 5 true (some .balanceMax)).getD ""
#guard witness? peak "review" peakStmt true (some .balanceMax) == some ([5,-4], -2, 3, 5)
#guard witness? peak "review" peakStmt true (some .sum) == none
#guard witness? peak "review" peakStmt true (some .balanceMin) == none
#guard refutation? peak "review" [5,-4] (-2) (-1) 5 true (some .balanceMax) == none
#guard refutation? peak "review" [1,-1] 2147483647 2147483647 0 true (some .balanceMax) == none
#guard Arithmetic.balanceMin.answer? [-1,1] (-2147483648) == none

private def reaches := Query.renderSpec ⟨.crossing .ge, []⟩ 5 ".ptr a, .num xs.length, .num key"
private def reachStmt := (refutation? reaches "reach" [0] 0 0 (-1) true (crossing := some .ge)).getD ""
#guard witness? reaches "reach" reachStmt true (crossing := some .ge) == some ([0],0,0,-1)
#guard witness? reaches "reach" reachStmt true (crossing := some .gt) == none
#guard refutation? reaches "reach" [] 1 0 (-1) true (crossing := some .ge) == none
#guard (refutation? reaches "reach" [2147483647,1] 2147483647 0 (-1) true (crossing := some .ge)).isSome
#guard refutation? reaches "reach" [2147483646,2] 2147483647 1 (-1) true (crossing := some .ge) == none
#guard (proof true (crossing := some .ge)).contains "theorem Audit.empty : ReturnsOn [] 0 (-1)"

-- A return from an overshoot and departure after a tie use different
-- first-hit conditions. The archived predicate must survive replay.
private def exactSum := Query.renderSpec ⟨.crossing .eq, []⟩ 5 ".num key, .ptr a, .num xs.length"
private def depart := Query.renderSpec ⟨.crossing .ne, []⟩ 5 ".num key, .ptr a, .num xs.length"
private def exactStmt := (refutation? exactSum "hit" [8,-5] 3 1 0 true (crossing := some .eq)).getD ""
private def departStmt := (refutation? depart "hit" [3,0,1] 3 2 0 true (crossing := some .ne)).getD ""
#guard witness? exactSum "hit" exactStmt true (crossing := some .eq) == some ([8,-5],3,1,0)
#guard witness? depart "hit" departStmt true (crossing := some .ne) == some ([3,0,1],3,2,0)
#guard witness? exactSum "hit" exactStmt true (crossing := some .ne) == none
#guard witness? depart "hit" departStmt true (crossing := some .eq) == none
#guard refutation? depart "hit" [2147483647,1] 2147483647 1 0 true (crossing := some .ne) == none

private def motion := Query.renderSpec ⟨.distance .variation, []⟩ 6 ".ptr a, .num xs.length, .num key"
private def motionStmt :=
  (refutation? motion "motion" [-2,0] 1 5 4 true (distance := some .variation)).getD ""
#guard witness? motion "motion" motionStmt true (distance := some .variation) == some ([-2,0],1,5,4)
#guard witness? motion "motion" motionStmt true (distance := some .deviation) == none
#guard refutation? motion "motion" [-2,0] 1 4 5 true (distance := some .variation) == none
#guard refutation? motion "motion" [2147483647,0] 0 2147483647 0 true (distance := some .variation) == none
#guard refutation? motion "motion" [-2,0] 1 5 4 true (keyed := false) (distance := some .variation) == none

private def product := folded "(· * ·)"
private def productMismatch :=
  (refutation? product "reviewed" [-2] 3 (-6) 1 true (some .product)).getD ""

#guard witness? product "reviewed" productMismatch true (some .product) == some ([-2], 3, -6, 1)
#guard witness? product "reviewed" productMismatch true (some .sum) == none
#guard witness? summed "reviewed" sumMismatch true (some .product) == none
#guard refutation? product "reviewed" [-1,0] (-2147483648) 0 1 true (some .product) == none
#guard seededProduct? [0,-1] (-2147483648) == some 0
#guard seededProduct? [] (-2147483648) == some (-2147483648)
#guard seededProduct? [2147483648] 0 == none
#guard seededProduct? [2,0] 1073741824 == none

private def below : List Query.CountWhere.Clause := [⟨.lt, .key⟩]
private def filtered := Query.renderSpec ⟨.sumWhere below, []⟩ 5 ".ptr a, .num xs.length, .num key"
private def filteredMismatch :=
  (refutation? filtered "reviewed" [-3,7,-2] 1 (-5) 2 true none (some below)).getD ""

#guard witness? filtered "reviewed" filteredMismatch true none (some below) ==
  some ([-3,7,-2], 1, -5, 2)
#guard witness? filtered "reviewed" filteredMismatch true none (some [⟨.gt, .key⟩]) == none
#guard witness? filtered "reviewed" filteredMismatch true (some .sum) == none
#guard witness? filtered "reviewed"
  (filteredMismatch.replace "expectedValue : Int := -5" "expectedValue : Int := -3")
  true none (some below) == none
-- The skipped 7 cannot rescue an overflowing prefix, even with later cancellation.
#guard refutation? filtered "reviewed" [-2147483648,7,-1,1] 2 (-2147483648) 0
  true none (some below) == none
#guard refutation? filtered "reviewed" [2147483648] 0 0 1 true none (some below) == none

private def flagSpec (scan : Query.Scan) :=
  Query.renderSpec ⟨.filtered scan below, []⟩ 5 ".ptr a, .num xs.length, .num key"

#guard (Query.generatedProof? (flagSpec .anyHit)).any (·.contains "theorem Audit.empty : ReturnsOn [] 0 0")
#guard (Query.generatedProof? (flagSpec .allHit)).any (·.contains "theorem Audit.empty : ReturnsOn [] 0 1")

-- Both possible flag values differ from the observed 2. A changed
-- expectation must fail because of the predicate and the scan itself.
private def flagRoundTrip (scan : Query.Scan) (xs : List Int) (expected : Int) : Bool := Id.run do
  let source := flagSpec scan
  let some query := Query.reviewed? source | return false
  let flag := query.op.flag?
  let some stmt := refutation? source "reviewed" xs 0 expected 2 (flag := flag) | return false
  let changed := stmt.replace s!"def expectedValue : Nat := {expected}"
    s!"def expectedValue : Nat := {1 - expected}"
  return flag.isSome &&
    witness? source "reviewed" stmt (flag := flag) == some (xs, 0, expected, 2) &&
    witness? source "reviewed" changed (flag := flag) == none &&
    refutation? source "reviewed" xs 0 (1 - expected) 2 (flag := flag) == none

#guard flagRoundTrip .anyHit [] 0
#guard flagRoundTrip .allHit [] 1
#guard flagRoundTrip .anyHit [0,-1] 1
#guard flagRoundTrip .allHit [0,-1] 0
#guard flagRoundTrip .anyHit [0,1] 0
#guard flagRoundTrip .allHit [-1,-1] 1
#guard refutation? (flagSpec .anyHit) "reviewed" [-1,-1] 0 2 1 (flag := some (.filtered .anyHit below)) == none
#guard refutation? (flagSpec .allHit) "reviewed" [] 2147483648 1 0 (flag := some (.filtered .allHit below)) == none

private def orderRoundTrip (every : Bool) (xs : List Int) (expected : Int) : Bool := Id.run do
  let source := Query.renderSpec ⟨.order .le every, []⟩ 3 ".num xs.length, .ptr a"
  let some query := Query.reviewed? source | return false
  let flag := query.op.flag?
  let some stmt := refutation? source "reviewed" xs 0 expected 2 (flag := flag) (keyed := false)
    | return false
  return flag.isSome && !query.keyed &&
    witness? source "reviewed" stmt (flag := flag) (keyed := false) == some (xs, 0, expected, 2) &&
    refutation? source "reviewed" xs 0 (1 - expected) 2 (flag := flag) (keyed := false) == none

#guard orderRoundTrip true [] 1
#guard orderRoundTrip false [] 0
#guard orderRoundTrip true [2,2,1] 0
#guard orderRoundTrip false [2,2,1] 1

private def indexSpec :=
  Query.renderSpec ⟨.indexWhere below, [⟨[], 3, some (-1)⟩]⟩ 4 ".ptr a, .num xs.length, .num key"

private def lastIndexSpec :=
  Query.renderSpec ⟨.lastIndexWhere below, [⟨[], 3, some (-1)⟩]⟩ 5 ".ptr a, .num xs.length, .num key"

#guard (Query.generatedProof? indexSpec).any (·.contains "theorem Audit.empty : ReturnsOn [] 0 (-1)")
#guard (Query.generatedProof? lastIndexSpec).any (·.contains "theorem Audit.empty : ReturnsOn [] 0 (-1)")

private def indexRoundTrip (source : String) (xs : List Int) (expected wrong : Int) : Bool := Id.run do
  let some query := Query.reviewed? source | return false
  let index := query.op.indexWhere?
  let some stmt := refutation? source "reviewed" xs 3 expected 9 query.op.signed (indexWhere := index)
    | return false
  let changed := stmt.replace s!"def expectedValue : Int := {expected}"
    s!"def expectedValue : Int := {wrong}"
  return query.op.signed && index.isSome &&
    witness? source "reviewed" stmt true (indexWhere := index) == some (xs, 3, expected, 9) &&
    witness? source "reviewed" changed true (indexWhere := index) == none &&
    refutation? source "reviewed" xs 3 wrong 9 true (indexWhere := index) == none

-- Distinguish the signed sentinel from length on a miss and reject a later match.
#guard indexRoundTrip indexSpec [] (-1) 0
#guard indexRoundTrip indexSpec [4,3] (-1) 2
#guard indexRoundTrip indexSpec [-8,4] 0 (-1)
#guard indexRoundTrip indexSpec [4,-8,-8] 1 2
#guard refutation? indexSpec "reviewed" [] 3 (-1) 0 (indexWhere := some (.first, below)) == none
#guard refutation? indexSpec "reviewed" [2147483648] 3 (-1) 0 true (indexWhere := some (.first, below)) == none

-- A repeated hit makes exchanging the first and last positions observable.
#guard indexRoundTrip indexSpec [-8,-8] 0 1
#guard indexRoundTrip lastIndexSpec [-8,-8] 1 0
#guard indexRoundTrip lastIndexSpec [4,-8,5,-8,3] 3 1
#guard indexRoundTrip lastIndexSpec [] (-1) 0
#guard indexRoundTrip lastIndexSpec [4,3] (-1) 2

#guard (proof false).contains "(n : Nat)"
#guard proof true == (proof false).replace "(n : Nat)" "(n : Int)"
#guard (proof true).contains "theorem Audit.empty : ReturnsOn [] 0 0"

end Theseus.Terminal.QueryBridge
