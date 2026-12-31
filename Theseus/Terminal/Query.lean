import Theseus.Framework.ScalarFlow
import Theseus.Terminal.Core
import Theseus.Terminal.QueryBridge
import Theseus.Terminal.CountWhere

/-! The author chooses the mathematical operation. Only argument roles and
    the private slot budget come from the selected C++ definition. -/
namespace Theseus.Terminal.Query
open Lean Framework.Buffer

inductive Kind where
  | equal | ne | lt | le | gt | ge | lower | upper
  deriving BEq, Inhabited

def kinds : List Kind := [.equal, .ne, .lt, .le, .gt, .ge, .lower, .upper]

def Kind.name : Kind → String
  | .equal => "count-equal"
  | .ne => "count-ne"
  | .lt => "count-lt"
  | .le => "count-le"
  | .gt => "count-gt"
  | .ge => "count-ge"
  | .lower => "lower-bound"
  | .upper => "upper-bound"

def Kind.sorted (kind : Kind) := kind == .lower || kind == .upper

def Kind.objective : Kind → String
  | .equal => "xs.count key"
  | .ne => "xs.countP (fun x => decide (x ≠ key))"
  | .lt => "xs.countP (fun x => decide (x < key))"
  | .le => "xs.countP (fun x => decide (x ≤ key))"
  | .gt => "xs.countP (fun x => decide (x > key))"
  | .ge => "xs.countP (fun x => decide (x ≥ key))"
  | .lower => "xs.findIdx (fun x => decide (key ≤ x))"
  | .upper => "xs.findIdx (fun x => decide (key < x))"

structure Sample where
  xs : List Int
  key : Int
  expected : Option Int

private def Extremum.proof (op : Extremum) : String :=
  let mode := if op == .minimum then "Min" else "Max"
  let order := if op == .minimum then "≤" else "≥"
  let strict := if op == .minimum then "<" else ">"
  s!"
theorem Audit.extremal (xs : List Int) (key : Int) (h : 0 < xs.length) :
    objective xs key ∈ xs ∧ ∀ x ∈ xs, objective xs key {order} x :=
  head{mode}_spec xs h

theorem Audit.atIndex (xs : List Int) (key : Int) (h : 0 < xs.length) (last : Bool) :
    objective xs key =
      getElem xs (argIndex xs (fun x y => if last then decide (x {order} y) else decide (x {strict} y)))
        (argIndexLt xs _ h) :=
  head{mode}_argIndex xs h last
"

def ArgExtremum.index (mode : ArgExtremum) (xs : List Int) : Nat :=
  (xs.zipIdx.foldl (fun best entry =>
    if mode.better entry.1 best.1 then entry else best) (xs.headD 0, 0)).2

private def Extremum.comparison (kind : Extremum) (ties : Bool) : String :=
  match kind, ties with
  | .minimum, false => "<"
  | .minimum, true => "≤"
  | .maximum, false => ">"
  | .maximum, true => "≥"

private def ArgExtremum.comparison (mode : ArgExtremum) := mode.kind.comparison mode.last

private def ArgExtremum.objective (mode : ArgExtremum) : String :=
  s!"(xs.zipIdx.foldl (fun best entry => if decide (entry.1 {mode.comparison} best.1) then entry else best) (xs.headD 0, 0)).2"

/-- This equality connects the public fold to the planner without
    importing the planner into Spec.lean. -/
private def ArgExtremum.bridge (mode : ArgExtremum) : String := s!"theorem argObjective (xs : List Int) (key : Int) :
    objective xs key = argIndex xs (fun x y => decide (x {mode.comparison} y)) := rfl

"

private def ArgExtremum.proof (mode : ArgExtremum) : String :=
  let order := if mode.kind == .minimum then "≤" else "≥"
  let tie := if mode.last then "≥" else "≤"
  s!"
theorem Audit.extremal (xs : List Int) (key : Int) (h : 0 < xs.length) :
    ∃ hi : objective xs key < xs.length, ∀ j (hj : j < xs.length),
      xs[objective xs key] {order} xs[j] ∧ (xs[objective xs key] = xs[j] → objective xs key {tie} j) :=
  argIndex_spec xs (fun x y => decide (x {mode.comparison} y))
    (fun x i y j => x {order} y ∧ (x = y → i {tie} j))
    (by intros; omega) (by intros; omega)
    (by simp only [decide_eq_true_eq]; intros; omega)
    (by simp only [decide_eq_true_eq]; intros; omega) h
"

/-- Count new highs or lows relative to a prior record. An inclusive
    mode also counts ties, including ties with the initial record. -/
structure RecordMode where
  kind : Extremum
  ties : Bool

def RecordMode.name (mode : RecordMode) : String :=
  (if mode.kind == .minimum then "record-low" else "record-high") ++
    (if mode.ties then "-or-tie" else "")

def RecordMode.count (mode : RecordMode) (xs : List Int) (key : Int) : Nat :=
  let best : Int → Int → Int := if mode.kind == .minimum then min else max
  ((xs.scanl best key).zip xs).countP fun pair => mode.kind.better mode.ties pair.2 pair.1

private def RecordMode.best (mode : RecordMode) :=
  if mode.kind == .minimum then "min" else "max"

private def RecordMode.cmp (mode : RecordMode) := mode.kind.comparison mode.ties

private def RecordMode.objective (mode : RecordMode) :=
  s!"((xs.scanl {mode.best} key).zip xs).countP (fun pair => decide (pair.2 {mode.cmp} pair.1))"

private def RecordMode.bridge (mode : RecordMode) := s!"def recordBest : Int → Int → Int := {mode.best}

theorem recordObjective (xs : List Int) (key : Int) :
    objective xs key = recordCount xs key recordBest (fun x y => decide (x {mode.cmp} y)) := rfl

"

private def RecordMode.proof (mode : RecordMode) := s!"
theorem Audit.recordAt (xs : List Int) (key : Int) (i : Nat) (h : i < xs.length) :
    objective (xs.take (i+1)) key = objective (xs.take i) key + 1 ↔
      ∀ z ∈ key :: xs.take i, xs[i] {mode.cmp} z := by
  simpa only [decide_eq_true_eq, recordObjective, recordBest] using
    recordStep_iff xs key {mode.best} (fun x y => decide (x {mode.cmp} y))
      (by intros; apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega) h

theorem Audit.recordBatches (xs ys : List Int) (key : Int) :
    objective (xs ++ ys) key = objective xs key + objective ys (xs.foldl {mode.best} key) :=
  recordAppend xs ys key {mode.best} (fun x y => decide (x {mode.cmp} y))
"

/-- Empty and paired inputs separate seeding from initialization at zero,
    and comparing with the accumulator from comparing with the seed. -/
def extremumProbes : List (List Int × Int) :=
  [([], -1), ([], 1), ([2,1], 0), ([-2,-1], 0), ([1,2], 0), ([-1,-2], 0),
   ([-2147483648,2147483647], 0), ([2147483647,-2147483648], 0)]

/-- Changing the order can make the first addition overflow even when
    the final mathematical sum would equal the seed. -/
def sumProbes : List (List Int × Int) :=
  [([], -7), ([2,3], 1), ([-2,-3], -1), ([5,-5], 0),
   ([-1,1], 2147483647), ([1,-1], 2147483647),
   ([1,-1], -2147483648), ([-1,1], -2147483648)]

/-- Multiplying by zero first avoids overflow. Multiplying by zero
    later cannot repair an earlier overflow. -/
def productProbes : List (List Int × Int) :=
  [([], -7), ([-2], 3), ([2,3], -1), ([-2,-3], 2), ([2], 1073741824),
   ([-1,0], -2147483648), ([0,-1], -2147483648),
   ([-2147483648,0], -1), ([0,-2147483648], -1)]

private def arithmeticOp : QueryBridge.Arithmetic → String
  | .sum | .balanceMin | .balanceMax => "(· + ·)"
  | .product => "(· * ·)"

/-- The default interview still distinguishes the eight named queries.
    Opt in to the wider interviews or select a filter separately. -/
inductive Operation where
  | named (kind : Kind)
  | extremum (kind : Extremum)
  | argExtremum (mode : ArgExtremum)
  | unseeded (kind : Extremum)
  | subarray (kind : Extremum) (nonempty : Bool)
  | arithmetic (kind : QueryBridge.Arithmetic)
  | excursion (kind : QueryBridge.Excursion)
  | distance (mode : QueryBridge.Distance)
  | crossing (mode : QueryBridge.Crossing)
  | window (mode : WindowMode)
  | filtered (scan : Scan) (clauses : List CountWhere.Clause)
  | sumWhere (clauses : List CountWhere.Clause)
  | indexWhere (clauses : List CountWhere.Clause)
  | lastIndexWhere (clauses : List CountWhere.Clause)
  | transition (op : CountWhere.Op)
  | records (mode : RecordMode)
  | pairCount (op : CountWhere.Op)
  | pairRun (op : CountWhere.Op)
  | adjacent (op : CountWhere.Op) (right : Bool)
  | order (op : CountWhere.Op) (every : Bool)

def Operation.countWhere := Operation.filtered .count

def Operation.name : Operation → String
  | .named k => k.name
  | .extremum .minimum => "seeded-min"
  | .extremum .maximum => "seeded-max"
  | .argExtremum mode => mode.name
  | .unseeded .minimum => "min-value"
  | .unseeded .maximum => "max-value"
  | .subarray kind nonempty =>
    (if kind == .minimum then "subarray-min" else "subarray-max") ++
      if nonempty then "-nonempty" else ""
  | .excursion .rise => "max-rise"
  | .excursion .drop => "max-drop"
  | .distance .deviation => "sum-abs-deviation"
  | .distance .variation => "total-variation"
  | .crossing .ge => "prefix-ge"
  | .crossing .gt => "prefix-gt"
  | .crossing .le => "prefix-le"
  | .crossing .lt => "prefix-lt"
  | .crossing .eq => "prefix-eq"
  | .crossing .ne => "prefix-ne"
  | .window (.first .ge) => "window-first-ge"
  | .window (.first .gt) => "window-first-gt"
  | .window (.first .le) => "window-first-le"
  | .window (.first .lt) => "window-first-lt"
  | .window (.first .eq) => "window-first-eq"
  | .window (.first .ne) => "window-first-ne"
  | .window .minimum => "window-min"
  | .window .maximum => "window-max"
  | .window (.index mode) => "window-" ++ mode.name
  | .arithmetic .sum => "seeded-sum"
  | .arithmetic .product => "seeded-product"
  | .arithmetic .balanceMin => "balance-min"
  | .arithmetic .balanceMax => "balance-max"
  | .filtered scan _ => scan.name
  | .sumWhere _ => "sum-where"
  | .indexWhere _ => "index-where"
  | .lastIndexWhere _ => "last-index-where"
  | .transition op => CountWhere.transitionName op
  | .records mode => mode.name
  | .pairCount op => CountWhere.pairCountName op
  | .pairRun op => CountWhere.pairRunName op
  | .adjacent op right => CountWhere.adjacentName op right
  | .order op every => CountWhere.orderName op every

def folds : List Operation :=
  [.extremum .minimum, .extremum .maximum, .arithmetic .sum, .arithmetic .product]

def balances : List Operation := [.arithmetic .balanceMin, .arithmetic .balanceMax]

def windows : List Operation :=
  [.window .minimum, .window .maximum,
   .window (.index ⟨.minimum,false⟩), .window (.index ⟨.minimum,true⟩),
   .window (.index ⟨.maximum,false⟩), .window (.index ⟨.maximum,true⟩)]

/-- The sums are -1, -1, 4, 4. Each of the six answers is distinct. -/
def windowProbe : List Int × Int := ([0,-1,0,4,0], 2)

def windowFirsts : List Operation :=
  [.window (.first .ge), .window (.first .gt), .window (.first .le),
   .window (.first .lt), .window (.first .eq), .window (.first .ne)]

def windowFirstInputs : List (List Int × Int) := [([-1,0],1), ([1,0],1)]

def excursions : List Operation := [.excursion .rise, .excursion .drop]

def distances : List Operation := [.distance .deviation, .distance .variation]

def crossings : List Operation :=
  [.crossing .ge, .crossing .gt, .crossing .le, .crossing .lt, .crossing .eq, .crossing .ne]

/-- Approach zero from each side. The two sums give a first hit
    at index zero, at index one, or no hit for each comparison. -/
def crossingInputs : List (List Int × Int) := [([-1,1],0), ([1,-1],0)]

def distanceProbe : List Int × Int := ([-2,0], 1)

def excursionProbe : List Int × Int := ([2], -1)

def balanceProbe : List Int × Int := ([5,-4], -2)

def argExtrema : List Operation :=
  [.argExtremum ⟨.minimum,false⟩, .argExtremum ⟨.minimum,true⟩,
   .argExtremum ⟨.maximum,false⟩, .argExtremum ⟨.maximum,true⟩]

def argProbe : List Int := [0,1,0,1]

def extrema : List Operation := argExtrema ++ [.unseeded .minimum, .unseeded .maximum]

/-- Both values fall outside the range of valid positions. -/
def extremumProbe : List Int := [-2,4,-2,4]

def recordModes : List Operation :=
  [.records ⟨.maximum,false⟩, .records ⟨.minimum,false⟩,
   .records ⟨.maximum,true⟩, .records ⟨.minimum,true⟩]

def recordProbe : List Int × Int := ([0,0,1], 0)

def transitionModes : List Operation :=
  ([.gt, .lt, .eq, .ne, .ge, .le] : List CountWhere.Op).map Operation.transition

/-- One rise, four ties and two falls give six distinct answers. -/
def transitionProbe : List Int × Int := ([1,1,1,1,1,0,-1], 0)

def pairCountModes : List Operation :=
  ([.gt, .lt, .eq, .ne, .ge, .le] : List CountWhere.Op).map Operation.pairCount

def pairCountProbe : List Int := [1,1,1,1,1,0,-1,0]

def pairRunModes : List Operation :=
  ([.gt, .lt, .eq, .ne, .ge, .le] : List CountWhere.Op).map Operation.pairRun

def pairRunProbe : List Int := [1,0,1,2,2,2,2,2,1]

def pairModes (make : CountWhere.Op → Bool → Operation) : List Operation :=
  ([.eq, .ne, .lt, .gt, .le, .ge] : List CountWhere.Op).flatMap fun op =>
    [make op false, make op true]

def adjacentModes := pairModes Operation.adjacent
def orderModes := pairModes Operation.order
def neighborModes := adjacentModes ++ orderModes ++ pairCountModes ++ pairRunModes
def subarrayModes : List Operation :=
  [.subarray .minimum false, .subarray .maximum false,
   .subarray .minimum true, .subarray .maximum true]

def sliceModes := neighborModes ++ extrema ++ subarrayModes

def keyedCore := kinds.map Operation.named ++ folds ++ transitionModes
def keyedModes := keyedCore ++ recordModes ++ balances ++ excursions ++ windows ++ distances ++ crossings ++ windowFirsts

private def contracts : List Operation := keyedModes ++ sliceModes

def parse (name : String) : IO Operation := do
  let some op := contracts.find? (·.name == name)
    | reject "invalid_input" s!"Unknown contract {name}. Choose one of {String.intercalate ", " (contracts.map Operation.name)}."
  return op

def Operation.signed : Operation → Bool
  | .extremum _ | .unseeded _ | .subarray .. | .excursion _ | .distance _ | .crossing _ | .window _ | .arithmetic _ | .sumWhere _ | .indexWhere _ | .lastIndexWhere _ => true
  | _ => false

def Operation.unseeded? : Operation → Option Extremum
  | .unseeded kind => some kind
  | _ => none

def Operation.subarray? : Operation → Option (Extremum × Bool)
  | .subarray kind nonempty => some (kind, nonempty)
  | _ => none

def Operation.requiresNonempty : Operation → Bool
  | .unseeded _ | .subarray _ true => true
  | _ => false

def Operation.window? : Operation → Option WindowMode
  | .window kind => some kind
  | _ => none

def Operation.crossing? : Operation → Option QueryBridge.Crossing
  | .crossing mode => some mode
  | _ => none

def Operation.distance? : Operation → Option QueryBridge.Distance
  | .distance mode => some mode
  | _ => none

def Operation.excursion? : Operation → Option QueryBridge.Excursion
  | .excursion kind => some kind
  | _ => none

def Operation.arithmetic? : Operation → Option QueryBridge.Arithmetic
  | .arithmetic kind => some kind
  | _ => none

def Operation.sumWhere? : Operation → Option (List CountWhere.Clause)
  | .sumWhere cs => some cs
  | _ => none

def Operation.indexWhere? : Operation → Option QueryBridge.Index
  | .indexWhere cs => some (.first, cs)
  | .lastIndexWhere cs => some (.last, cs)
  | _ => none

def Operation.flag? : Operation → Option QueryBridge.Flag
  | .filtered scan cs => if flagScans.contains scan then some (.filtered scan cs) else none
  | .order op every => some (.order op every)
  | _ => none

private def Extremum.pick (kind : Extremum) : String :=
  if kind == .maximum then "max" else "min"

private def Extremum.sums (kind : Extremum) : String :=
  s!"xs.scanl (fun acc x => {kind.pick} 0 acc + x) 0"

private def excursionGaps : QueryBridge.Excursion → String
  | .rise => "List.zipWith (fun x low => x - low) xs (xs.scanl min key).tail"
  | .drop => "List.zipWith (fun x high => high - x) xs (xs.scanl max key).tail"

private def crossingPredicate (mode : QueryBridge.Crossing) (reference := "key") : String :=
  let op := match mode with
    | .ge => "≥"
    | .gt => ">"
    | .le => "≤"
    | .lt => "<"
    | .eq => "="
    | .ne => "≠"
  s!"(fun total => decide (total {op} {reference}))"

private def firstWindowStop (mode : QueryBridge.Crossing) : String :=
  "let stop := (List.range xs.length).findIdx (fun i => decide (key.toNat ≤ i+1) && " ++
    crossingPredicate mode "(0 : Int)" ++ " (((xs.take (i+1)).drop (i+1-key.toNat)).sum)); "

private def crossingIndex (mode : QueryBridge.Crossing) : String :=
  s!"let sums := (xs.scanl (· + ·) 0).tail; let i := sums.findIdx {crossingPredicate mode}; "

private def distanceObjective (mode : QueryBridge.Distance) : String :=
  let deltas := match mode with
    | .deviation => "xs.map (· - key)"
    | .variation => "List.zipWith (· - ·) xs (key :: xs)"
  s!"(({deltas}).map fun d => max d (-d)).sum"

private def windowSums :=
  "let sums := (List.range (xs.length + 1 - key.toNat)).map fun i => ((xs.drop i).take key.toNat).sum; "

private def ArgExtremum.windowBridge (mode : ArgExtremum) : String :=
  let maximum := mode.kind == .maximum
  s!"abbrev windowMaximum := {maximum}
abbrev windowLast := {mode.last}
abbrev windowPick : Int → Int → Int := if windowMaximum then max else min

theorem windowObjective (xs : List Int) (key : Int) :
    objective xs key = windowIndex xs key.toNat windowMaximum windowLast := rfl

"

def Operation.objective : Operation → String
  | .named k => k.objective
  | .extremum .minimum => "xs.foldl min key"
  | .extremum .maximum => "xs.foldl max key"
  | .argExtremum mode => mode.objective
  | .unseeded .minimum => "xs.foldl min (xs.headD 0)"
  | .unseeded .maximum => "xs.foldl max (xs.headD 0)"
  | .subarray kind nonempty =>
    let seed := if nonempty then "(xs.headD 0)" else "0"
    s!"({kind.sums}).tail.foldl {kind.pick} {seed}"
  | .window (.index mode) =>
    windowSums ++ s!"if xs.length < key.toNat then -1 else Int.ofNat (sums.zipIdx.foldl (fun best entry => if decide (entry.1 {mode.comparison} best.1) then entry else best) (sums.headD 0, 0)).2"
  | .window .maximum => windowSums ++ "sums.foldl max (sums.headD 0)"
  | .window .minimum => windowSums ++ "sums.foldl min (sums.headD 0)"
  | .window (.first mode) => firstWindowStop mode ++
    "if stop < xs.length then (stop : Int) + 1 - (key.toNat : Int) else -1"
  | .crossing mode => crossingIndex mode ++ "if i < sums.length then (i : Int) else -1"
  | .distance mode => distanceObjective mode
  | .excursion kind => s!"({excursionGaps kind}).foldl max 0"
  | .arithmetic .balanceMin => "(xs.scanl (· + ·) key).foldl min key"
  | .arithmetic .balanceMax => "(xs.scanl (· + ·) key).foldl max key"
  | .arithmetic kind => s!"xs.foldl {arithmeticOp kind} key"
  | .filtered scan clauses => CountWhere.objective clauses scan
  | .transition op => CountWhere.transitionObjective op
  | .records mode => mode.objective
  | .pairCount op => CountWhere.pairCountObjective op
  | .pairRun op => CountWhere.pairRunObjective op
  | .adjacent op right => CountWhere.adjacentObjective op right
  | .order op every => CountWhere.orderObjective op every
  | .indexWhere cs =>
    s!"let i := {CountWhere.objective cs .find}; if i < xs.length then (i : Int) else -1"
  | .lastIndexWhere cs => s!"(({CountWhere.objective cs .lastEnd} : Nat) : Int) - 1"
  | .sumWhere cs => s!"xs.foldl {CountWhere.sumStep cs} 0"

def Operation.clauses : Operation → List CountWhere.Clause
  | .filtered _ cs | .sumWhere cs | .indexWhere cs | .lastIndexWhere cs => cs
  | _ => []

/-- A literal-only predicate does not need a scalar argument from C++.
    The shared Lean interface can still quantify over an ignored key. -/
def Operation.requiresKey : Operation → Bool
  | .adjacent .. | .order .. | .pairCount _ | .pairRun _ | .argExtremum _ | .unseeded _ | .subarray .. => false
  | .filtered _ cs | .sumWhere cs | .indexWhere cs | .lastIndexWhere cs =>
    cs.any fun c => c.rhs == .key
  | _ => true

/-- The C++ slot is always called key in the shared interface, but it
    need not be a fixed comparator. Keep the semantic role in the report. -/
def Operation.withKeyRole (op : Operation) (base : Json) : Json := Id.run do
  if !op.requiresKey then return base
  let role := match op with
    | .transition _ | .excursion _ | .distance .variation => "previous"
    | .records _ => "record"
    | .window _ => "width"
    | .arithmetic _ | .extremum _ => "seed"
    | _ => "comparison"
  return base.setObjVal! "keyRole" (js role)

def Operation.orderProbes : Operation → List (List Int × Int)
  | .filtered scan cs =>
    let mixed := CountWhere.orderProbes scan cs
    if flagScans.contains scan then
      -- The empty slice separates the two flags. Repeated hits
      -- distinguish existence from a count, even for a tautology.
      [([], 0)] ++ CountWhere.repeatedHits cs ++ mixed
    else mixed
  | .pairRun _ =>
    [([],0), ([0],0), ([0,0],0), ([0,1],0), ([1,0],0), ([3,1,2,2],0), ([1,2,3,0],0),
      (pairRunProbe,0), ([-2147483648,2147483647,-2147483648],0)]
  | .pairCount _ =>
    [([],0), ([0],0), ([0,0],0), ([0,1],0), ([1,0],0), ([1,2,3],0), ([2,2,2],0),
      (pairCountProbe,0), ([-2147483648,2147483647,-2147483648],0)]
  | .adjacent .. | .order .. =>
    [([],0), ([0],0), ([0,0],0), ([0,1],0), ([1,0],0),
      ([1,1,0],0), ([1,0,0],0), ([-2147483648,2147483647,-2147483648],0)]
  | .records _ =>
    [([],0), ([1,1],0), ([-1,-1],0), ([1,0,1],0), ([-1,0,-1],0),
      ([2,0,1],0), ([-2,0,-1],0), recordProbe, ([-2147483648,2147483647],0)]
  | .transition _ =>
    [([],0), ([1,1],0), ([-1,-1],0), ([1,0],0), ([-1,0],0), transitionProbe,
      ([-2147483648,2147483647],2147483647)]
  | .sumWhere cs => CountWhere.sumProbes cs
  | .indexWhere cs | .lastIndexWhere cs =>
    [([], 0)] ++ CountWhere.repeatedHits cs ++ CountWhere.orderProbes .find cs
  | .unseeded _ =>
    [([],0), ([-1],0), ([1],0), ([-2,-3],0), ([3,2],0), (extremumProbe,0),
      ([-2147483648,2147483647],0)]
  | .argExtremum _ =>
    [([],0), ([0],0), ([0,0],0), ([0,1],0), ([1,0],0), (argProbe,0),
      ([2147483647,-2147483648,-2147483648,2147483647],0)]
  | .subarray .. =>
    [([],0), ([1],0), ([-1],0), ([2,-1,3],0), ([-2,1,-3],0), ([-2,3,4],0), ([2,-3,-4],0),
     ([2147483647,1,-1],0), ([-2147483648,-1,1],0)]
  | .extremum _ => extremumProbes
  | .window _ =>
    windowFirstInputs ++ [windowProbe, ([2,-3,1],2), ([],1), ([1],0), ([-2,-3],1), ([3,2],1), ([1],2),
      ([2147483647,1],3), ([-1,2147483647,1,-1],3), ([2147483647,1],1)]
  | .crossing _ => crossingInputs ++
    [([],0), ([-1],0), ([4,-3,6],7), ([2147483647,1],2147483647), ([-2147483648,-1],-2147483648),
     ([2147483647,1],0), ([-2147483648,-1],0)]
  | .distance _ =>
    [distanceProbe, ([],1), ([2147483647,0],0), ([2147483647,2147483647],0), ([-2147483648],0)]
  | .excursion _ =>
    [excursionProbe, ([],1), ([2,-3,1],0), ([-2,3,-1],0),
      ([2147483647],-1), ([-2147483648],0), ([-1,2147483647],0), ([1,-2147483648],0)]
  | .arithmetic .sum => sumProbes
  | .arithmetic .balanceMin | .arithmetic .balanceMax =>
    [([1,1],0), ([-1,-1],0), ([1,-2],0), ([-1,2],0), balanceProbe] ++ sumProbes
  | .arithmetic .product => productProbes
  | .named _ => []

structure Intent where
  op : Operation
  samples : List Sample := []

/-- A transitive relation and whether the caller asks for a flag.
    A first repeat only rules out equal neighbors, not all duplicates. -/
private def Operation.orderAudit? : Operation → Option (CountWhere.Op × Bool)
  | .order .ne true | .adjacent .eq true => none
  | .order op true => some (op, true)
  | .adjacent op true => some (op.complement, false)
  | _ => none

private structure Violation where
  sample : Nat
  xs : List Int
  index : Nat
  previous : Int
  current : Int

private def violation? (op : CountWhere.Op) (xs : List Int) (sample : Nat) : Option Violation := do
  let i := CountWhere.adjacent op.complement true xs
  return ⟨sample, xs, i, ← xs[i-1]?, ← xs[i]?⟩

private def violations (op : CountWhere.Op) (samples : List Sample) : List Violation :=
  samples.zipIdx.filterMap fun (row, i) => violation? op row.xs i

private def Violation.detail (v : Violation) : Json :=
  obj [("index",toJson v.index), ("previous",toJson v.previous), ("current",toJson v.current)]

private structure ReadingPair where
  start : Nat
  stop : Nat
  earlier : Int
  later : Int
  gap : Int

/-- Number the opening reading zero. For a sample, compare all ordered
    pairs through the first unsafe endpoint or the end of the batch. -/
private def readingPair (kind : QueryBridge.Excursion) (xs : List Int) (key : Int) : ReadingPair := Id.run do
  let readings := key :: xs
  let mut best : ReadingPair := ⟨0, 0, key, key, 0⟩
  for (later, j) in readings.zipIdx do
    for (earlier, i) in (readings.take (j+1)).zipIdx do
      let gap := if kind == .rise then later - earlier else earlier - later
      if gap > best.gap then best := ⟨i, j, earlier, later, gap⟩
    if best.gap > 2147483647 then break
  return best

private def ReadingPair.detail (p : ReadingPair) : Json :=
  obj [("start",toJson p.start), ("endInclusive",toJson p.stop),
    ("earlier",toJson p.earlier), ("later",toJson p.later), ("difference",toJson p.gap),
    ("role",js (if p.gap > 2147483647 then "overflow" else "optimum"))]

def excursionOverflow? (kind : QueryBridge.Excursion) (row : Sample) : Option Json := do
  let p := readingPair kind row.xs row.key
  guard (p.gap > 2147483647)
  let (a,b) := if kind == .rise then (p.later,p.earlier) else (p.earlier,p.later)
  return obj [("index",toJson (p.stop-1)), ("accumulator",toJson a), ("operand",toJson b),
    ("operator",js "-"), ("exactResult",js (toString p.gap)), ("prefix",toJson (row.xs.take p.stop))]

private def pairName (i : Nat) := s!"Audit.orderedPair{i}"

private def ReadingPair.lemmaText (p : ReadingPair) (row : Sample) (i : Nat)
    (kind : QueryBridge.Excursion) : String :=
  let xs := (toJson row.xs).compress
  let readings := (toJson (row.key :: row.xs)).compress
  let gap := if kind == .rise then s!"({p.later} : Int) - ({p.earlier})"
    else s!"({p.earlier} : Int) - ({p.later})"
  let evidence := if p.gap > 2147483647 then s!"2147483647 < {gap}"
    else s!"objective {xs} ({row.key}) = {gap}"
  let proof := if p.gap > 2147483647 then "decide" else s!"rw [Audit.sample{i}.2]; decide"
  s!"
theorem {pairName i} :
    {p.start} ≤ {p.stop} ∧
    ({readings} : List Int)[{p.start}]? = some ({p.earlier}) ∧
    ({readings} : List Int)[{p.stop}]? = some ({p.later}) ∧
    {gap} = {p.gap} ∧ {evidence} := by
  {proof}
"

private structure Interval where
  start : Nat
  values : List Int

private def interval (op : CountWhere.Op) (xs : List Int) : Interval :=
  let n := CountWhere.pairRun op xs
  let start := CountWhere.firstWindow op xs n
  ⟨start, (xs.drop start).take n⟩

private def Interval.detail (v : Interval) : Json :=
  obj [("start",toJson v.start), ("endExclusive",toJson (v.start + v.values.length)),
    ("values",toJson v.values)]

private def Interval.overflow (v : Interval) : Bool :=
  v.values.sum < -2147483648 || v.values.sum > 2147483647

/-- Recover an explanation independently by enumerating the at most
    136 nonempty intervals of a sample. On overflow stop at the first
    offending endpoint. A missing interval means an excluded empty call. -/
private def sumInterval? (kind : Extremum) (nonempty : Bool) (xs : List Int) : Option Interval := Id.run do
  let better := fun x y : Int => if kind == .maximum then decide (x > y) else decide (x < y)
  let mut winner : Option Interval := if nonempty then none else some ⟨0, []⟩
  for stop in [1:xs.length+1] do
    for start in [0:stop] do
      let values := (xs.drop start).take (stop - start)
      if winner.all (fun best => better values.sum best.values.sum) then
        winner := some ⟨start, values⟩
    if let some w := winner then
      if w.overflow then return winner
  return winner

private def Interval.sumDetail (v : Interval) : Json :=
  v.detail.mergeObj (obj [("sum",toJson v.values.sum),
    ("role",js (if v.overflow then "overflow" else "optimum"))])

private def windowInterval? (kind : WindowMode) (xs : List Int) (key : Int) : Option Interval := do
  let w ← kind.windowWitness? xs key
  return ⟨w.start, (xs.drop w.start).take (w.endExclusive - w.start)⟩

private def Interval.windowDetail (v : Interval) (mode : WindowMode) : Json :=
  match mode with
  | .first _ => if v.overflow then v.sumDetail else v.sumDetail.setObjVal! "role" (js "hit")
  | _ => v.sumDetail

private def windowName (i : Nat) := s!"Audit.window{i}"

private def sumName (i : Nat) := s!"Audit.sumInterval{i}"

private inductive IntervalProof where
  | subarray (nonempty : Bool)
  | window (mode : WindowMode)

private def Interval.sumLemma (v : Interval) (row : Sample) (i : Nat)
    (mode : IntervalProof) : String :=
  let xs := (toJson row.xs).compress
  let n := v.values.length
  let values := (toJson v.values).compress
  let term := s!"({values} : List Int).sum"
  let (name, size) := match mode with
    | .subarray nonempty => (sumName i, if nonempty then s!"0 < {n} ∧ " else "")
    | .window _ =>
      let op := if v.overflow then "≤" else "="
      (windowName i, s!"{n} {op} ({row.key} : Int).toNat ∧ ")
  let evidence := if v.overflow then
      if v.values.sum > 2147483647 then s!"2147483647 < {term}" else s!"{term} < -2147483648"
    else match mode with
      | .window (.index _) | .window (.first _) => s!"objective {xs} ({row.key}) = ({v.start} : Int)"
      | _ => s!"objective {xs} ({row.key}) = {term}"
  let proof := if v.overflow then "decide" else s!"rw [Audit.sample{i}.2]; decide"
  s!"
theorem {name} :
    {size}{v.start} + {n} ≤ ({xs} : List Int).length ∧
    (({xs} : List Int).drop {v.start}).take {n} = {values} ∧
    {term} = {v.values.sum} ∧ {evidence} := by
  {proof}
"

private def intervalName (sample : Nat) := s!"Audit.interval{sample}"

/-- Check both maximality and the tie break. An earlier start cannot
    produce a matching interval of the same length. -/
private def Interval.lemmaText (v : Interval) (row : Sample) (sample : Nat) : String :=
  let xs := (toJson row.xs).compress
  let n := v.values.length
  s!"
theorem {intervalName sample} :
    objective {xs} ({row.key}) = {n} ∧
    (({xs} : List Int).drop {v.start}).take {n} = {(toJson v.values).compress} ∧
    Audit.window {xs} {n} {v.start} = true ∧
    (List.range {v.start}).any (Audit.window {xs} {n}) = false := by decide
"

/-- Diagnostics describe the contract on the given input. Only a
    generated example gets a sample number and a named proof. -/
def Operation.explainInput (op : Operation) (xs : List Int) (key : Int) (base : Json) : Json := Id.run do
  if let .window kind := op then
    let some v := windowInterval? kind xs key | return base
    return base.setObjVal! "window" (v.windowDetail kind)
  if let .excursion kind := op then
    return base.setObjVal! "orderedPair" (readingPair kind xs key).detail
  if let .subarray kind nonempty := op then
    let some v := sumInterval? kind nonempty xs | return base
    return base.setObjVal! "sumInterval" v.sumDetail
  if let .pairRun relation := op then
    return base.setObjVal! "longestInterval" (interval relation xs).detail
  let some (relation, _) := op.orderAudit? | return base
  let some v := violation? relation xs 0 | return base
  return base.setObjVal! "firstViolation" v.detail

private def Violation.name (v : Violation) := s!"Audit.violation{v.sample}"

private def Violation.lemmaText (v : Violation) : String :=
  let xs := (toJson v.xs).compress
  s!"
theorem {v.name} :
    Audit.prefixLength {xs} = {v.index} ∧
    ({xs} : List Int)[{v.index - 1}]? = some ({v.previous}) ∧
    ({xs} : List Int)[{v.index}]? = some ({v.current}) := by decide
"

private def balanceProof (minimum : Bool) : String :=
  let lemma := if minimum then "balanceMin_spec" else "balanceMax_spec"
  let order := if minimum then "≤" else "≥"
  s!"
theorem Audit.attained (xs : List Int) (key : Int) :
    ∃ i ≤ xs.length, objective xs key = (xs.take i).foldl (· + ·) key :=
  ({lemma} xs key).1

theorem Audit.optimal (xs : List Int) (key : Int) :
    ∀ i ≤ xs.length, objective xs key {order} (xs.take i).foldl (· + ·) key :=
  ({lemma} xs key).2
"

private def windowSumProof (kind : Extremum) : String :=
  let lemma := if kind == .minimum then "windowMin_spec" else "windowMax_spec"
  let order := if kind == .minimum then "≥" else "≤"
  s!"
theorem Audit.short (xs : List Int) (key : Int) (h : xs.length < key.toNat) :
    objective xs key = 0 :=
  windowShort xs key.toNat {kind.pick} h

theorem Audit.attained (xs : List Int) (key : Int) (h : key.toNat ≤ xs.length) :
    ∃ i : Nat, i + key.toNat ≤ xs.length ∧ objective xs key = ((xs.drop i).take key.toNat).sum :=
  ({lemma} xs key.toNat h).1

theorem Audit.optimal (xs : List Int) (key : Int) (h : key.toNat ≤ xs.length) :
    ∀ i : Nat, i + key.toNat ≤ xs.length → ((xs.drop i).take key.toNat).sum {order} objective xs key :=
  ({lemma} xs key.toNat h).2
"

private def windowIndexProof (mode : ArgExtremum) : String :=
  let order := if mode.kind == .minimum then "≥" else "≤"
  let tie := if mode.last then "≤" else "≥"
  s!"
theorem Audit.missing (xs : List Int) (key : Int) :
    objective xs key = -1 ↔ xs.length < key.toNat :=
  windowIndexMissing_iff xs key.toNat windowMaximum windowLast

theorem Audit.short (xs : List Int) (key : Int) (h : xs.length < key.toNat) :
    objective xs key = -1 :=
  (Audit.missing xs key).2 h

theorem Audit.attained (xs : List Int) (key : Int) (h : key.toNat ≤ xs.length) :
    let i := (objective xs key).toNat
    0 ≤ objective xs key ∧ i + key.toNat ≤ xs.length ∧
      windowBest xs key.toNat windowPick = ((xs.drop i).take key.toNat).sum := by
  rw [windowObjective, windowIndexFull _ _ _ _ h, Int.toNat_natCast]
  exact ⟨Int.natCast_nonneg _, (windowRank xs key.toNat windowMaximum windowLast h).1,
    windowStartBest xs key.toNat windowMaximum windowLast h⟩

theorem Audit.optimal (xs : List Int) (key : Int) (h : key.toNat ≤ xs.length) :
    let i := (objective xs key).toNat
    ∀ j : Nat, j + key.toNat ≤ xs.length →
      ((xs.drop j).take key.toNat).sum {order} ((xs.drop i).take key.toNat).sum ∧
      (((xs.drop j).take key.toNat).sum = ((xs.drop i).take key.toNat).sum → j {tie} i) := by
  rw [windowObjective, windowIndexFull _ _ _ _ h, Int.toNat_natCast]
  exact (windowRank xs key.toNat windowMaximum windowLast h).2
"

private def windowFirstProof := "
theorem Audit.first (xs : List Int) (key : Int) (positive : 0 < key) :
    (objective xs key = -1 ∧ ∀ j : Nat, j + key.toNat ≤ xs.length →
      windowTest (windowSum xs key.toNat j) = false) ∨
    ∃ i : Nat, i + key.toNat ≤ xs.length ∧ objective xs key = i ∧
      windowTest (windowSum xs key.toNat i) = true ∧
      ∀ j < i, windowTest (windowSum xs key.toNat j) = false :=
  windowAnswer_spec xs key.toNat windowTest (by omega)

theorem Audit.missing (xs : List Int) (key : Int) (positive : 0 < key) :
    objective xs key = -1 ↔ ∀ j : Nat, j + key.toNat ≤ xs.length →
      windowTest (windowSum xs key.toNat j) = false :=
  windowAnswer_miss_iff xs key.toNat windowTest (by omega)

theorem Audit.appendCall (xs ys : List Int) (key : Int)
    (valid : allowed xs key) (found : objective xs key ≠ -1)
    (length : (xs ++ ys).length ≤ 2147483647)
    (items : ∀ y ∈ ys, -2147483648 ≤ y ∧ y ≤ 2147483647) :
    ReturnsOn (xs ++ ys) key (objective xs key) := by
  have inside := windowStop_lt xs key.toNat windowTest found
  have more := windowExtend xs ys key.toNat windowTest found
  have same : objective (xs ++ ys) key = objective xs key := more.1
  rw [← same]
  apply Audit.allCalls
  refine ⟨length, valid.2.1, ?_, ?_⟩
  · intro x hx
    exact (List.mem_append.mp hx).elim (valid.2.2.1 x) (items x)
  · change ∀ j ∈ List.range (min (xs ++ ys).length (windowStop (xs ++ ys) key.toNat windowTest + 1)),
      Fits (rollingSum (xs ++ ys) key.toNat (j+1)) ∧
      (key.toNat ≤ j → Fits ((((xs ++ ys).take j).drop (j+1-key.toNat)).sum))
    rw [more.2]
    intro j hj
    have used := List.mem_range.mp hj
    have early : j < xs.length := by omega
    have old : j ∈ List.range (min xs.length (windowStop xs key.toNat windowTest + 1)) :=
      List.mem_range.mpr (by omega)
    rw [rollingSum, List.take_append_of_le_length early,
      List.take_append_of_le_length (Nat.le_of_lt early)]
    exact valid.2.2.2 j old
"

private def windowProof (mode : WindowMode) : String := Id.run do
  let ranking ← match mode with
    | .index position => pure (windowIndexProof position)
    | .first _ => return windowFirstProof
    | .maximum => pure (windowSumProof .maximum)
    | .minimum => pure (windowSumProof .minimum)
  return ranking ++ "
theorem Audit.bounded (xs : List Int) (key lo hi : Int)
    (length : xs.length ≤ 2147483647) (width : 0 < key ∧ key ≤ 2147483647)
    (items : ∀ x ∈ xs, lo ≤ x ∧ x ≤ hi)
    (lower : -2147483648 ≤ key * lo) (upper : key * hi ≤ 2147483647) :
    allowed xs key := by
  have safe := windowRangeFits xs key lo hi width.1 items lower upper
  exact ⟨length, width, safe.1, fun j _ => safe.2 j _ (Nat.le_refl _),
    fun j _ _ => safe.2 j _ (by omega)⟩

theorem Audit.boundedCall (xs : List Int) (key lo hi : Int)
    (length : xs.length ≤ 2147483647) (width : 0 < key ∧ key ≤ 2147483647)
    (items : ∀ x ∈ xs, lo ≤ x ∧ x ≤ hi)
    (lower : -2147483648 ≤ key * lo) (upper : key * hi ≤ 2147483647) :
    ReturnsOn xs key (objective xs key) :=
  Audit.allCalls xs key (Audit.bounded xs key lo hi length width items lower upper)
"

private def subarrayProof (kind : Extremum) (nonempty : Bool) : String :=
  let base := if kind == .minimum then "subarrayMin" else "subarrayMax"
  let lemma := base ++ if nonempty then "Nonempty_spec xs h" else "_spec xs"
  let premise := if nonempty then " (h : 0 < xs.length)" else ""
  let witness := if nonempty then "mid ≠ [] ∧ " else ""
  let condition := if nonempty then "mid ≠ [] → " else ""
  let order := if kind == .minimum then "≥" else "≤"
  let bound := if kind == .minimum then "-2147483648 ≤ mid.sum" else "mid.sum ≤ 2147483647"
  s!"
theorem Audit.attained (xs : List Int) (key : Int){premise} :
    ∃ pre mid post : List Int, xs = pre ++ mid ++ post ∧ {witness}objective xs key = mid.sum :=
  ({lemma}).1

theorem Audit.optimal (xs : List Int) (key : Int){premise} :
    ∀ pre mid post : List Int, xs = pre ++ mid ++ post → {condition}mid.sum {order} objective xs key :=
  ({lemma}).2

theorem Audit.safe (xs : List Int) (items : ∀ x ∈ xs, -2147483648 ≤ x ∧ x ≤ 2147483647) :
    (∀ z ∈ {kind.sums}, -2147483648 ≤ z ∧ z ≤ 2147483647) ↔
    ∀ pre mid post : List Int, xs = pre ++ mid ++ post → {bound} :=
  {base}Safe_iff xs items
"

private def excursionProof (kind : QueryBridge.Excursion) : String :=
  let base := if kind == .rise then "rise" else "drop"
  let changeSum := (Operation.subarray (if kind == .rise then .maximum else .minimum) false).objective
  let rhs := if kind == .rise then changeSum else s!"-({changeSum})"
  let gap := if kind == .rise then "mid.getLastD 0 - mid.headD 0" else "mid.headD 0 - mid.getLastD 0"
  s!"
theorem Audit.attained (xs : List Int) (key : Int) :
    ∃ pre mid post : List Int, key :: xs = pre ++ mid ++ post ∧ mid ≠ [] ∧ objective xs key = {gap} :=
  ({base}_spec xs key).1

theorem Audit.optimal (xs : List Int) (key : Int) :
    ∀ pre mid post : List Int, key :: xs = pre ++ mid ++ post → mid ≠ [] → {gap} ≤ objective xs key :=
  ({base}_spec xs key).2

theorem Audit.safe (xs : List Int) (key : Int) :
    (∀ z ∈ {excursionGaps kind}, -2147483648 ≤ z ∧ z ≤ 2147483647) ↔
    objective xs key ≤ 2147483647 :=
  {base}Safe_iff xs key

def Audit.bestChange (xs : List Int) : Int := {rhs}

theorem Audit.fromChanges (xs : List Int) (key : Int) :
    objective (xs.scanl (· + ·) key).tail key = Audit.bestChange xs :=
  {base}FromChanges xs key

theorem Audit.toChanges (xs : List Int) (key : Int) :
    objective xs key = Audit.bestChange (List.zipWith (· - ·) xs (key :: xs)) := by
  have h := Audit.fromChanges (List.zipWith (· - ·) xs (key :: xs)) key
  rw [readingsFromChanges, List.tail_cons] at h
  exact h

theorem Audit.shifted (xs : List Int) (key offset : Int) :
    objective (xs.map (· + offset)) (key + offset) = objective xs key := by
  rw [Audit.toChanges, changes_translate, ← Audit.toChanges]

theorem Audit.changeDomain (xs : List Int) (key : Int) :
    allowed (xs.scanl (· + ·) key).tail key ↔
      xs.length ≤ 2147483647 ∧
      (∀ z ∈ xs.scanl (· + ·) key, -2147483648 ≤ z ∧ z ≤ 2147483647) ∧
      Audit.bestChange xs ≤ 2147483647 := by
  have same : key :: (xs.scanl (· + ·) key).tail = xs.scanl (· + ·) key := by
    cases xs <;> simp [List.scanl_cons]
  unfold allowed
  rw [Audit.safe, Audit.fromChanges, same, List.length_tail, List.length_scanl, Nat.add_sub_cancel]

theorem Audit.changeCall (xs : List Int) (key : Int)
    (length : xs.length ≤ 2147483647)
    (levels : ∀ z ∈ xs.scanl (· + ·) key, -2147483648 ≤ z ∧ z ≤ 2147483647)
    (bound : Audit.bestChange xs ≤ 2147483647) :
    ReturnsOn (xs.scanl (· + ·) key).tail key (Audit.bestChange xs) := by
  rw [← Audit.fromChanges]
  exact Audit.allCalls _ _ ((Audit.changeDomain xs key).2 ⟨length, levels, bound⟩)
"

private def crossingProof (mode : QueryBridge.Crossing) : String :=
  let hit := crossingPredicate mode
  s!"
theorem Audit.first (xs : List Int) (key : Int) :
    let hit := {hit}
    (objective xs key = -1 ∧ ∀ j < xs.length, hit ((xs.take (j+1)).foldl (· + ·) 0) = false) ∨
    ∃ i < xs.length, objective xs key = i ∧ hit ((xs.take (i+1)).foldl (· + ·) 0) = true ∧
      ∀ j < i, hit ((xs.take (j+1)).foldl (· + ·) 0) = false :=
  prefixAnswer_spec xs {hit}

theorem Audit.appendCall (xs ys : List Int) (key : Int)
    (valid : allowed xs key) (found : objective xs key ≠ -1)
    (length : (xs ++ ys).length ≤ 2147483647)
    (items : ∀ y ∈ ys, -2147483648 ≤ y ∧ y ≤ 2147483647) :
    ReturnsOn (xs ++ ys) key (objective xs key) := by
  have more := prefixExtend xs ys {hit} found
  have same : objective (xs ++ ys) key = objective xs key := more.1
  rw [← same]
  apply Audit.allCalls
  refine ⟨length, ?_, ?_⟩
  · intro x hx
    rw [List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | left | right
    · exact valid.2.1 _ List.mem_cons_self
    · exact valid.2.1 _ (List.mem_cons_of_mem _ left)
    · exact items _ right
  · change ∀ z ∈ checkedTotals (xs ++ ys) {hit}, Fits z
    rw [more.2]
    exact valid.2.2
"

private def distanceProof (mode : QueryBridge.Distance) : String :=
  let variation := mode == .variation
  let next := if variation then "(xs.getLastD key)" else "key"
  s!"
theorem Audit.batches (xs ys : List Int) (key : Int) :
    objective (xs ++ ys) key = objective xs key + objective ys {next} :=
  distanceAppend xs ys key {variation}

theorem Audit.steady (xs : List Int) (key : Int) :
    objective xs key = 0 ↔ ∀ x ∈ xs, x = key :=
  distanceZero_iff xs key {variation}

theorem Audit.shift (xs : List Int) (key offset : Int) :
    objective (xs.map (· + offset)) (key + offset) = objective xs key :=
  distanceShift xs key {variation} offset

theorem Audit.span (xs : List Int) (key x y : Int)
    (hx : x ∈ key :: xs) (hy : y ∈ key :: xs) :
    max (x - y) (y - x) ≤ objective xs key :=
  distanceBound xs key {variation} x y hx hy

theorem Audit.safe (xs : List Int) (key : Int) :
    (∀ j ∈ List.range (xs.length+1), Fits (objective (xs.take j) key)) ↔
      objective xs key ≤ 2147483647 :=
  distanceSafe_iff xs key {variation}

theorem Audit.boundedCall (xs : List Int) (key lo hi : Int)
    (length : xs.length ≤ 2147483647) (bounds : -2147483648 ≤ lo ∧ hi ≤ 2147483647)
    (items : ∀ x ∈ key :: xs, lo ≤ x ∧ x ≤ hi)
    (budget : (xs.length : Int) * (hi - lo) ≤ 2147483647) :
    ReturnsOn xs key (objective xs key) := by
  apply Audit.allCalls
  refine ⟨length, ?_, Int.le_trans (distanceBudget xs key lo hi {variation} items) budget⟩
  intro x hx
  have := items x hx
  omega
"

private def Intent.orderProof (intent : Intent) : String := Id.run do
  if let .argExtremum mode := intent.op then return mode.proof
  if let .records mode := intent.op then return mode.proof
  if let .distance mode := intent.op then return distanceProof mode
  if let .crossing mode := intent.op then return crossingProof mode
  if let .excursion kind := intent.op then
    return excursionProof kind ++ String.join (intent.samples.zipIdx.map fun (row,i) =>
      (readingPair kind row.xs row.key).lemmaText row i kind)
  if let .arithmetic .balanceMin := intent.op then return balanceProof true
  if let .arithmetic .balanceMax := intent.op then return balanceProof false
  if let .unseeded kind := intent.op then return kind.proof
  if let .window kind := intent.op then
    return windowProof kind ++ String.join (intent.samples.zipIdx.filterMap fun (row,i) =>
      (windowInterval? kind row.xs row.key).map (·.sumLemma row i (.window kind)))
  if let .subarray kind nonempty := intent.op then
    return subarrayProof kind nonempty ++ String.join (intent.samples.zipIdx.filterMap fun (row,i) =>
      (sumInterval? kind nonempty row.xs).map (·.sumLemma row i (.subarray nonempty)))
  if let .pairRun op := intent.op then
    return CountWhere.pairRunProof op ++ String.join (intent.samples.zipIdx.map fun (row,i) =>
      (interval op row.xs).lemmaText row i)
  let some (op, flag) := intent.op.orderAudit? | return ""
  return CountWhere.prefixProof op flag ++ String.join ((violations op intent.samples).map (·.lemmaText))

def Intent.explainOrder (intent : Intent) (base : Json) : Json := Id.run do
  if let .excursion kind := intent.op then
    let rows := intent.samples.zipIdx.map fun (row,i) =>
      (readingPair kind row.xs row.key).detail.mergeObj (obj [("sample",toJson i), ("lemma",js (pairName i))])
    return base.setObjVal! "orderedPairs" (toJson rows)
  if let .window kind := intent.op then
    let rows := intent.samples.zipIdx.filterMap fun (row,i) => do
      let v ← windowInterval? kind row.xs row.key
      return (v.windowDetail kind).mergeObj (obj [("sample",toJson i), ("lemma",js (windowName i))])
    return base.setObjVal! "windows" (toJson rows)
  if let .subarray kind nonempty := intent.op then
    let rows := intent.samples.zipIdx.filterMap fun (row, i) => do
      let v ← sumInterval? kind nonempty row.xs
      return v.sumDetail.mergeObj (obj [("sample",toJson i), ("lemma",js (sumName i))])
    return base.setObjVal! "sumIntervals" (toJson rows)
  if let .pairRun op := intent.op then
    let rows := intent.samples.zipIdx.map fun (row, i) =>
      (interval op row.xs).detail.mergeObj (obj [("sample",toJson i), ("lemma",js (intervalName i))])
    return base.setObjVal! "longestIntervals" (toJson rows)
  let some (op, _) := intent.op.orderAudit? | return base
  let rows := (violations op intent.samples).map fun v =>
    v.detail.mergeObj (obj [("sample",toJson v.sample), ("lemma",js v.name)])
  return base.setObjVal! "firstViolations" (toJson rows)

/-- Record the author's examples as checked facts about this exact spec.
    The only interpolated data are parsed integers and lists of integers. -/
private def Sample.lemmaText (row : Sample) (i : Nat) : String :=
  let args := s!"{(toJson row.xs).compress} ({row.key})"
  let claim := match row.expected with
    | some n => s!"allowed {args} ∧ objective {args} = {n} := by unfold allowed objective; decide"
    | none => s!"¬ allowed {args} := by unfold allowed; decide"
  s!"theorem Audit.sample{i} : {claim}\n"

private def Sample.callText (row : Sample) (i : Nat) : String := Id.run do
  let some n := row.expected | return ""
  let args := s!"{(toJson row.xs).compress} ({row.key})"
  let value := if n < 0 then s!"({n})" else toString n
  return s!"
theorem Audit.call{i} : ReturnsOn {args} {value} := by
  rw [← Audit.sample{i}.2]
  exact Audit.allCalls _ _ Audit.sample{i}.1
"

structure Template where
  spec : String
  proof : String
  report : Json
  review : List String

def Operation.domain (op : Operation) : String :=
  "xs.length ≤ 2147483647" ++ match op with
    | .named k => if k.sorted then " ∧ xs.Pairwise (· ≤ ·)" else ""
    | .filtered .. | .indexWhere _ | .lastIndexWhere _ | .transition _ | .records _ | .adjacent .. | .order .. | .pairCount _ | .pairRun _ | .argExtremum _ => ""
    | .sumWhere cs => " ∧ (∀ x ∈ key :: xs, -2147483648 ≤ x ∧ x ≤ 2147483647)" ++
        s!" ∧ ∀ z ∈ xs.scanl {CountWhere.sumStep cs} 0, -2147483648 ≤ z ∧ z ≤ 2147483647"
    | .window (.first mode) =>
      " ∧ (0 < key ∧ key ≤ 2147483647) ∧ (∀ x ∈ xs, -2147483648 ≤ x ∧ x ≤ 2147483647) ∧ " ++
      firstWindowStop mode ++ "∀ j ∈ List.range (min xs.length (stop+1)), " ++
      "(let z := ((xs.take (j+1)).drop (j+1-key.toNat)).sum; -2147483648 ≤ z ∧ z ≤ 2147483647)" ++
      " ∧ (key.toNat ≤ j → let z := ((xs.take j).drop (j+1-key.toNat)).sum; -2147483648 ≤ z ∧ z ≤ 2147483647)"
    | .window _ =>
      " ∧ (0 < key ∧ key ≤ 2147483647) ∧ (∀ x ∈ xs, -2147483648 ≤ x ∧ x ≤ 2147483647)" ++
      " ∧ (∀ j ∈ List.range (xs.length+1), let z := ((xs.take j).drop (j-key.toNat)).sum; -2147483648 ≤ z ∧ z ≤ 2147483647)" ++
      " ∧ ∀ j ∈ List.range xs.length, key.toNat ≤ j → let z := ((xs.take j).drop (j+1-key.toNat)).sum; -2147483648 ≤ z ∧ z ≤ 2147483647"
    | .crossing mode => " ∧ (∀ x ∈ key :: xs, -2147483648 ≤ x ∧ x ≤ 2147483647) ∧ " ++
        crossingIndex mode ++ "∀ z ∈ sums.take (i+1), -2147483648 ≤ z ∧ z ≤ 2147483647"
    | .distance mode => " ∧ (∀ x ∈ key :: xs, -2147483648 ≤ x ∧ x ≤ 2147483647)" ++
        s!" ∧ {distanceObjective mode} ≤ 2147483647"
    | .excursion kind => " ∧ (∀ x ∈ key :: xs, -2147483648 ≤ x ∧ x ≤ 2147483647)" ++
        s!" ∧ ∀ z ∈ {excursionGaps kind}, -2147483648 ≤ z ∧ z ≤ 2147483647"
    | .subarray kind nonempty =>
        let items := "∀ x ∈ xs, -2147483648 ≤ x ∧ x ≤ 2147483647"
        let inputs := if nonempty then "0 < xs.length ∧ " ++ items else items
        s!" ∧ ({inputs}) ∧ ∀ z ∈ {kind.sums}, -2147483648 ≤ z ∧ z ≤ 2147483647"
    | .unseeded _ => " ∧ 0 < xs.length ∧ ∀ x ∈ xs, -2147483648 ≤ x ∧ x ≤ 2147483647"
    | .extremum _ => " ∧ (-2147483648 ≤ key ∧ key ≤ 2147483647)" ++
        " ∧ ∀ x ∈ xs, -2147483648 ≤ x ∧ x ≤ 2147483647"
    | .arithmetic kind => " ∧ (∀ x ∈ xs, -2147483648 ≤ x ∧ x ≤ 2147483647)" ++
        s!" ∧ ∀ z ∈ xs.scanl {arithmeticOp kind} key, -2147483648 ≤ z ∧ z ≤ 2147483647"

private def marker (name : String) := "-- Theseus " ++ name ++ " "

private def header (op : Operation) : String :=
  let (metadata, binder) := match op with
    | .named _ | .extremum _ | .arithmetic _ | .excursion _ | .distance _ | .crossing _ | .window _ | .transition _ | .records _ => ("", "key")
    | .adjacent .. | .order .. | .pairCount _ | .pairRun _ | .argExtremum _ | .unseeded _ | .subarray .. => ("", "_")
    | .filtered _ clauses | .sumWhere clauses | .indexWhere clauses | .lastIndexWhere clauses =>
      (marker op.name ++ CountWhere.encode clauses ++ "\n",
        if op.requiresKey then "key" else "_")
  let domainKey := if op.signed && op.indexWhere?.isNone && op.unseeded?.isNone && op.subarray?.isNone then "key" else "_"
  let result := if op.signed then "Int" else "Nat"
  metadata ++ s!"import Imported
import Theseus.Behavior

namespace App
open Theseus

def allowed (xs : List Int) ({domainKey} : Int) : Prop := {op.domain}
def objective (xs : List Int) ({binder} : Int) : {result} := {op.objective}

theorem nonempty : allowed [1] 2 := by unfold allowed; decide
"

/-- Render a query for a checked layout. The caller supplies the Lean
    argument expressions in declaration order, separated by comma and space. -/
def renderSpec (intent : Intent) (slots : Nat) (values : String) : String :=
  header intent.op ++ String.join (intent.samples.zipIdx.map fun (row,i) => row.lemmaText i) ++
    QueryBridge.spec slots values (values.contains ".num key") ++ "\nend App\n"

private def renderProof (intent : Intent) (slots : Nat) (values : List String) : String :=
  let keyed := values.contains ".num key"
  let binder := if keyed then "x" else "_"
  let args := LoopSyntax.layoutArgs values ".ptr a" ".num xs.length"
  let bridge := match intent.op with
    | .argExtremum mode => mode.bridge
    | .window (.index mode) => mode.windowBridge
    | .window (.first mode) => "abbrev windowTest : Int → Bool := " ++ crossingPredicate mode "(0 : Int)" ++ "\n\n"
    | .records mode => mode.bridge
    | _ => ""
  s!"import Spec
import Theseus.Framework.ScalarInfer
import Theseus.Framework.ScalarWitness
import Theseus.Logic.SegmentSound

namespace App
open Theseus Framework Framework.Buffer.Scalar Logic

def selected := cpp_select% (definition program symbol)
def layout : Layout Int := layoutOf selected fun a n {binder} => [{args}]
abbrev spec := Contract program symbol layout allowed (fun _ => {slots}) (fun xs k => objective xs k)

{bridge}cpp_readonly_plan selected
cpp_readonly_prove selected
" ++ QueryBridge.proof intent.op.signed intent.op.flag? intent.op.indexWhere? keyed intent.op.requiresNonempty intent.op.window? intent.op.crossing? ++
    intent.orderProof ++ String.join (intent.samples.zipIdx.map fun (row,i) => row.callText i) ++
    "\nend App\n"

-- Recover only literal arguments. The final round trip checks the theorem
-- names, both occurrences of the arguments and the entire proof text.
private def readLemma (signed : Bool) (line : String) : Option Sample := do
  guard (line.length ≤ 600)
  let (list, arg, expected) ← match line.splitOn " " with
    | _ :: _ :: _ :: "allowed" :: xs :: k :: "∧" :: "objective" :: _ :: _ :: "=" :: n :: _ =>
      let value ← n.toInt?
      guard (if signed then -2147483648 ≤ value && value ≤ 2147483647 else 0 ≤ value)
      pure (xs, k, some value)
    | _ :: _ :: _ :: "¬" :: "allowed" :: xs :: k :: _ => pure (xs, k, none)
    | _ => none
  let items ← (← list.dropPrefix? "[").dropSuffix? "]"
  let xs ← if items.isEmpty then pure [] else (items.toString.splitOn ",").mapM String.toInt?
  let key ← (← (← arg.dropPrefix? "(").dropSuffix? ")").toString.toInt?
  guard (xs.length ≤ 16 && (key :: xs).all (fun n => -2147483648 ≤ n && n ≤ 2147483647))
  return ⟨xs, key, expected⟩

private def reconstruct (source : String) : Option (Intent × Nat × List String) := do
  let readFilter := fun (name : String) => do
    let marked ← source.dropPrefix? (marker name)
    (CountWhere.parse ((marked.toString.splitOn "\n").headD "")).toOption
  let op ← if source.startsWith (marker "sum-where") then
      Operation.sumWhere <$> readFilter "sum-where"
    else if source.startsWith (marker "last-index-where") then
      Operation.lastIndexWhere <$> readFilter "last-index-where"
    else if source.startsWith (marker "index-where") then
      Operation.indexWhere <$> readFilter "index-where"
    else if let some scan := scans.find? (fun s => source.startsWith (marker s.name)) then
      Operation.filtered scan <$> readFilter scan.name
    else contracts.find? (fun candidate => source.startsWith (header candidate))
  let tail ← source.dropPrefix? (header op)
  let [examples, body] := tail.toString.splitOn "\ndef privateSlots : Nat := " | none
  let digits :: _ :: arguments :: _ := body.splitOn "\n" | none
  guard (digits.length ≤ 10)
  let slots ← digits.toNat?
  let [_, operands] := arguments.splitOn " := [" | none
  let values := (← operands.dropSuffix? "]").toString.splitOn ", "
  let keyed := values.contains ".num key"
  guard (keyed || !op.requiresKey)
  let required := [".ptr a", ".num xs.length"] ++ if keyed then [".num key"] else []
  guard (values.length == required.length && required.all values.contains)
  guard (values.length + 1 ≤ slots && slots ≤ 2^31 - 2)
  let lines := (examples.splitOn "\n").dropLast
  guard (lines.length ≤ 32)
  let samples ← lines.mapM (readLemma op.signed)
  let intent : Intent := ⟨op, samples⟩
  guard (renderSpec intent slots (String.intercalate ", " values) == source)
  return (intent, slots, values)

/-- Refuse arbitrary Lean prefixes. A custom objective can read App.program,
    so unchanged source alone need not preserve its meaning after an edit. -/
def generatedSpec (source : String) : Bool :=
  (reconstruct source).isSome

structure Reviewed where
  proof : String
  op : Operation
  samples : List Sample
  arguments : List String
  slots : Nat

def Reviewed.keyed (query : Reviewed) : Bool := query.arguments.contains ".num key"

def Reviewed.roles (query : Reviewed) : List String :=
  query.arguments.map fun a =>
    if a == ".ptr a" then "data" else if a == ".num key" then "key" else "length"

/-- Recover the positive proof from the reviewed specification alone. A changed
    body must satisfy the original argument order, examples and slot budget. -/
def reviewed? (source : String) : Option Reviewed := do
  let (intent, slots, values) ← reconstruct source
  return ⟨renderProof intent slots values, intent.op, intent.samples, values, slots⟩

def generatedProof? (source : String) : Option String :=
  (reviewed? source).map (·.proof)

/-- A test predicate for the application's own test runner. Only fixed C++
    tokens and integer literals are emitted. Supply the function at the call
    site so no symbol spelling, linkage or header location has to be guessed. -/
def Reviewed.regression (query : Reviewed) (xs : List Int) (key expected : Int) : String :=
  let types := query.arguments.map fun arg => if arg == ".ptr a" then "const int*" else "int"
  let actuals := query.arguments.map fun arg =>
    if arg == ".ptr a" then "xs" else if arg == ".num xs.length" then toString xs.length else toString key
  -- As in Witness.caller, the empty slice has a valid base and length zero.
  let data := if xs.isEmpty then "0" else String.intercalate ", " (xs.map toString)
  "inline bool theseus_regression(int (*query)(" ++ String.intercalate ", " types ++ ")) {\n" ++
  "    const int xs[] = {" ++ data ++ "};\n" ++
  "    return query(" ++ String.intercalate ", " actuals ++ ") == " ++ toString expected ++ ";\n}\n"

/-- Use the reviewed declaration order for both live and replayed
    counterexamples. An unused logical key is absent from the C++ call. -/
def Reviewed.refuted (query : Reviewed) (xs : List Int) (key expected observed : Int)
    (archived : Bool := false) : Json :=
  let witness := obj [("xs",toJson xs), ("key",toJson key), ("expected",toJson expected),
    ("observed",toJson observed)]
  let input := if query.keyed then s!"{xs} with key {key}" else toString xs
  let model := if archived then "archived model" else "model"
  query.op.explainInput xs key <| status "refuted" [("witness",witness),
    ("regression_cpp",js (query.regression xs key expected)),
    ("message",js s!"On {input}, the {model} returned {observed}. Expected {expected}.")]

def fitsSignature (decl : Json) : Bool :=
  let types := (rows decl "parameters").toList.map fun p => str p "type"
  (field decl "receiver").isNull && str decl "result" == "int" &&
    [1,2].contains (types.count "int") && (types.filter (· != "int")) == ["const int *"]

def checkSignature (decl : Json) : IO Unit := do
  unless fitsSignature decl do
    reject "unsupported" "Query contracts require an int return, one const int* and one or two int parameters."

def discoverLayout (fn : Func) (op : Option Operation := none) : IO (Scalar.Flow.Plan × List String) := do
  let plan ← match Scalar.Flow.infer fn with
    | .ok plan => pure plan
    | .error why => reject "unsupported" s!"Cannot infer a read-only query layout. {why}"
  if let some kind := op then
    if plan.arg.isEmpty && kind.requiresKey then
      reject "unsupported" s!"{kind.name} needs a key or seed parameter in addition to the length."
  unless (plan.locals.lookup plan.lo).isSome && (plan.locals.lookup plan.result).isSome do
    reject "unsupported" "The read-only planner needs a local induction variable and a returned local."
  let roles := plan.params.map fun id =>
    if id == plan.ptr then "data" else if id == plan.len then "length" else "key"
  return (plan,roles)

def prepare (intent : Intent) (decl : Json) (fn : Func) : IO Template := do
  let kind := intent.op
  checkSignature decl
  let (plan,roles) ← discoverLayout fn (some kind)
  let values := plan.params.map fun id =>
    if id == plan.ptr then ".ptr a" else if id == plan.len then ".num xs.length" else ".num key"
  let domain := kind.domain
  let spec := renderSpec intent plan.slots (String.intercalate ", " values)
  let proof := renderProof intent plan.slots values
  let report := obj [("name", js kind.name), ("roles", toJson roles), ("slots", toJson plan.slots),
    ("parameters", field decl "parameters"), ("domain", js domain), ("objective", js kind.objective),
    ("examples", toJson intent.samples.length)]
  return ⟨spec, proof, intent.explainOrder (kind.withKeyRole report), [
    s!"Review {kind.name} for ({String.intercalate ", " roles}) with {plan.slots} private slots.",
    s!"Require {domain}. Return {kind.objective} and preserve caller blocks.",
    "Review Spec.lean before locking. Generation has not checked the proof."]⟩

end Theseus.Terminal.Query
