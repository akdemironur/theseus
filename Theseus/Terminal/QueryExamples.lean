import Theseus.Terminal.Query

/-! Interview the author about a query independently of any implementation.
    Null is an explicit domain exclusion, never an unknown expected value. -/
namespace Theseus.Terminal.Query
open Lean

private def parseSample (j : Json) (signed optionalKey : Bool) : Except String Sample := do
  let noKey := optionalKey && (j.getObjVal? "key").toOption.isNone
  unless (← j.getObj?).size == (if noKey then 2 else 3) do throw "Expected xs, key and expected"
  let xs : List Int ← fromJson? (← j.getObjVal? "xs")
  let key ← if noKey then pure 0 else (← j.getObjVal? "key").getInt?
  let result ← j.getObjVal? "expected"
  let expected ← if result.isNull then pure none else some <$> result.getInt?
  if let some n := expected then
    if signed then
      unless -2147483648 ≤ n && n ≤ 2147483647 do throw "Expected a signed 32-bit result"
    else unless 0 ≤ n do throw "Expected a nonnegative result"
  unless xs.length ≤ 16 do throw "Use at most 16 elements per example"
  unless (key :: xs).all (fun n => -2147483648 ≤ n && n ≤ 2147483647) do
    throw "Elements and key must be signed 32-bit integers"
  return ⟨xs, key, expected⟩

private def parseSamples (data : Array Json) (signed optionalKey : Bool) : IO (List Sample) := do
  data.toList.zipIdx.mapM fun (j,i) => do
    match parseSample j signed optionalKey with
    | .ok row => return row
    | .error why => reject "invalid_input" s!"Example {i}. {why}" [("index",toJson i)]

private def readSamples (file : Option String) (signed : Bool := false)
    (optionalKey : Bool := false) : IO (List Sample) := do
  parseSamples (← readExampleRows file) signed optionalKey

def predict (xs : List Int) (key : Int) (kind : Kind) : Option Nat := do
  if kind.sorted then guard (xs.Pairwise (· ≤ ·))
  return match kind with
    | .equal => xs.count key
    | .ne => xs.countP (· != key)
    | .lt => xs.countP (· < key)
    | .le => xs.countP (· ≤ key)
    | .gt => xs.countP (· > key)
    | .ge => xs.countP (· ≥ key)
    | .lower => xs.findIdx (key ≤ ·)
    | .upper => xs.findIdx (key < ·)

def Operation.answer (op : Operation) (xs : List Int) (key : Int) : Option Int := do
  match op with
  | .named kind => return (← predict xs key kind : Nat)
  | .filtered scan clauses => return CountWhere.answer scan clauses xs key
  | .transition op => return CountWhere.transitions op xs key
  | .records mode => return mode.count xs key
  | .pairCount op => return CountWhere.pairCount op xs
  | .pairRun op => return CountWhere.pairRun op xs
  | .argExtremum mode => return mode.index xs
  | .unseeded kind => kind.unseeded? xs
  | .subarray kind nonempty => kind.subarray? nonempty xs
  | .adjacent op right => return CountWhere.adjacent op right xs
  | .order op every => return CountWhere.orderFlag op every xs
  | .indexWhere cs => return CountWhere.indexAnswer cs xs key
  | .lastIndexWhere cs => return CountWhere.lastIndexAnswer cs xs key
  | .sumWhere cs => CountWhere.sumAnswer? cs xs key
  | .extremum kind =>
    guard ((key :: xs).all fun x => -2147483648 ≤ x && x ≤ 2147483647)
    return kind.value xs key
  | .arithmetic kind => kind.answer? xs key
  | .excursion kind => kind.answer? xs key
  | .window mode => mode.answer? xs key
  | .distance mode => mode.answer? xs key
  | .crossing mode => mode.answer? xs key

private def probes : Nat → List (List Int)
  | 0 => [[]]
  | n+1 => (probes n).flatMap fun xs => [-1,0,1].map (· :: xs)

/-- Minimize the largest remaining group. Use the shortest input on a tie.
    Predictions are about the contracts only. No C++ input is executed. -/
private def question (options : List Kind) : Json := Id.run do
  let mut best := options.length
  let mut result := Json.null
  for n in [1:5] do
    for xs in probes n do
      let predictions := options.map (predict xs 0)
      let answers := predictions.eraseDups
      let worst := answers.foldl (fun k a => max k (predictions.count a)) 0
      if worst ≥ best then continue
      let groups := answers.map fun answer =>
        let left := options.filter fun kind => predict xs 0 kind == answer
        obj [("expected",toJson answer),("contracts",toJson (left.map Kind.name))]
      result := obj [("xs",toJson xs),("key",toJson 0),("answers",toJson groups),
        ("maxRemaining",toJson worst)]
      best := worst
      if best == 1 then return result
  return result

private def overflowAt (xs : List Int) (i : Nat) (a : Int) (op : String) (b value : Int) : Json :=
  obj [("index",toJson i), ("accumulator",toJson a), ("operand",toJson b),
    ("operator",js op), ("exactResult",js (toString value)), ("prefix",toJson (xs.take (i+1)))]

private def distanceOverflow? (mode : QueryBridge.Distance) (row : Sample) : Option Json := do
  let mut ref := row.key
  let mut total := 0
  for (x, i) in row.xs.zipIdx do
    let hi := max x ref
    let lo := min x ref
    let gap := hi - lo
    if gap > 2147483647 then return overflowAt row.xs i hi "-" lo gap
    if total + gap > 2147483647 then return overflowAt row.xs i total "+" gap (total + gap)
    total := total + gap
    if mode == .variation then ref := x
  none

/-- Examples have already been checked for signed operands and a signed
    seed. Report the first overflowing operation, even if a later step
    brings the mathematical result back into range. Keep the full decimal
    result for clients whose JSON numbers lose precision above 2^53. -/
private def overflow? (op : Operation) (row : Sample) : Option Json := do
  if let .distance mode := op then return ← distanceOverflow? mode row
  if let .window kind := op then return ← kind.windowOverflow? row.xs row.key
  if let .excursion kind := op then return ← excursionOverflow? kind row
  let (kind, initial) ← match op with
    | .arithmetic kind => some (kind, row.key)
    | .sumWhere _ | .subarray .. | .crossing _ => some (QueryBridge.Arithmetic.sum, 0)
    | _ => none
  let mut acc := initial
  for (x, i) in row.xs.zipIdx do
    if let .sumWhere cs := op then
      unless CountWhere.matches cs x row.key do continue
    if let .subarray mode _ := op then
      acc := if mode == .maximum then max 0 acc else min 0 acc
    let (symbol, value) := match kind with
      | .sum | .balanceMin | .balanceMax => ("+", acc + x)
      | .product => ("*", acc * x)
    if value < -2147483648 || 2147483647 < value then
      return overflowAt row.xs i acc symbol x value
    if let .crossing mode := op then
      if mode.hit row.key value then break
    acc := value
  none

private def explainPrediction (op : Operation) (row : Sample) (description : Json) : Json :=
  match overflow? op row with
  | some value => op.explainInput row.xs row.key (description.setObjVal! "overflow" value)
  | none => op.explainInput row.xs row.key description

private def withExclusions (op : Operation) (samples : List Sample) (base : Json) : Json := Id.run do
  if op.arithmetic?.isNone && op.sumWhere?.isNone && op.subarray?.isNone && op.excursion?.isNone &&
      op.window?.isNone && op.distance?.isNone && op.crossing?.isNone then return base
  let records := samples.zipIdx.filterMap fun (row, i) => do
    guard row.expected.isNone
    let problem ← overflow? op row
    return obj [("sample",toJson i), ("overflow",problem)]
  return base.setObjVal! "exclusions" (toJson records)

private def matching {α : Type} (name : α → String) (answer : α → List Int → Int → Option Int)
    (options : List α) (samples : List Sample)
    (detail : α → Sample → Json → Json := fun _ _ => id) : IO (List α) := do
  let mut left := options
  for (row,i) in samples.zipIdx do
    let matchesRow := left.filter fun k => answer k row.xs row.key == row.expected
    if matchesRow.isEmpty then
      let predictions := left.map fun k => detail k row
        (obj [("name",js (name k)),("expected",toJson (answer k row.xs row.key))])
      reject "inconsistent" s!"Example {i} rules out every remaining contract. Check the examples or write a custom spec."
        [("index",toJson i),("predictions",toJson predictions),("expected",toJson row.expected)]
    left := matchesRow
  return left

private def compatible (options : List Kind) (samples : List Sample) : IO (List Kind) :=
  matching Kind.name (fun k xs key => (predict xs key k).map Int.ofNat) options samples

private def worstGroup (predictions : List (Option Int)) : Nat :=
  predictions.eraseDups.foldl (fun n a => max n (predictions.count a)) 0

private def bestProbe (options : List Operation) (inputs : List (List Int)) (key : Int := 0) : List Int := Id.run do
  let mut best := options.length + 1
  let mut chosen := []
  for xs in inputs do
    let worst := worstGroup (options.map (·.answer xs key))
    if worst ≥ best then continue
    chosen := xs
    best := worst
    if best == 1 then break
  return chosen

/-- Space the first tie, rise and fall two positions apart to separate
    endpoints. Prefer a shorter follow-up when equally informative. -/
def adjacentQuestion (options : List Operation) : List Int :=
  bestProbe options [[0,0], [0,1], [1,0], [0,1,0], [0,0,1], [0,0,-1], [0,0,0,1,2,1]]

/-- Empty input separates the quantifiers. One pair of each possible
    ordering then determines the comparison. -/
def orderQuestion (options : List Operation) : List Int :=
  bestProbe options [[], [0,0], [0,1], [1,0]]

private def narrowNamed (data : Array Json) (modes : List Operation) :
    IO (List Sample × List Operation) := do
  let samples ← parseSamples data (modes.any (·.signed)) (!(modes.any (·.requiresKey)))
  let options ← matching Operation.name Operation.answer modes samples explainPrediction
  return (samples, options)

private def describeNamed (file : Option String) (flag : String) (modes : List Operation)
    (probe : List Operation → List Int × Int) (samples : List Sample) (options : List Operation) : Json := Id.run do
  let base := status "suggestions" [("examples",toJson samples.length),
    ("considered",toJson modes.length), ("candidates",toJson (options.map Operation.name))]
  if let [chosen] := options then
    let args := ["--contract",chosen.name] ++ file.toList.flatMap (fun f => ["--examples",f])
    let base := Intent.explainOrder ⟨chosen, samples⟩ (chosen.withKeyRole base)
    return (withExclusions chosen samples base).mergeObj (obj [("decision",js "unique"),("arguments",toJson args),
      ("domain",js chosen.domain), ("objective",js chosen.objective),
      ("next",js s!"Review --contract {chosen.name} with start --preview and the same examples.")])
  let (xs, key) := probe options
  let predictions := options.map (·.answer xs key)
  let answers := predictions.eraseDups.map fun a =>
    let group := options.filter (·.answer xs key == a)
    obj [("expected",toJson a), ("contracts",toJson (group.map Operation.name))]
  let q := obj [("xs",toJson xs), ("answers",toJson answers), ("maxRemaining",toJson (worstGroup predictions))]
  let q := if modes.any (·.requiresKey) then q.setObjVal! "key" (toJson key) else q
  return base.mergeObj (obj [("decision",js "ambiguous"), ("question",q),
    ("next",js s!"Supply the intended answer and rerun spec {flag} with the updated examples.")])

private def inferNamed (file : Option String) (flag : String) (modes : List Operation)
    (probe : List Operation → List Int × Int) : IO Json := do
  let (samples, options) ← narrowNamed (← readExampleRows file) modes
  return describeNamed file flag modes probe samples options

def inferBalance (file : Option String) : IO Json :=
  inferNamed file "--infer-balance" (folds ++ balances) (fun _ => balanceProbe)

def inferFold (file : Option String) : IO Json :=
  inferNamed file "--infer-fold" folds (fun _ => ([-2],3))

def inferRecords (file : Option String) : IO Json :=
  inferNamed file "--infer-records" recordModes (fun _ => recordProbe)

def inferTransition (file : Option String) : IO Json :=
  inferNamed file "--infer-transition" transitionModes (fun _ => transitionProbe)

def inferPairCount (file : Option String) : IO Json :=
  inferNamed file "--infer-pair-count" pairCountModes (fun _ => (pairCountProbe, 0))

def inferExtremum (file : Option String) : IO Json :=
  inferNamed file "--infer-extremum" extrema fun options =>
    (bestProbe options [[0,0], [0,1], [1,0], argProbe, extremumProbe], 0)

def inferArgExtremum (file : Option String) : IO Json :=
  inferNamed file "--infer-arg-extremum" argExtrema fun options =>
    (bestProbe options [[0,0], [0,1], [1,0], argProbe], 0)

def inferPairRun (file : Option String) : IO Json :=
  inferNamed file "--infer-pair-run" pairRunModes (fun _ => (pairRunProbe, 0))

def inferAdjacent (file : Option String) : IO Json :=
  inferNamed file "--infer-adjacent" adjacentModes (fun left => (adjacentQuestion left, 0))

def inferOrder (file : Option String) : IO Json :=
  inferNamed file "--infer-order" orderModes (fun left => (orderQuestion left, 0))

/-- Three uniform triples leave at most two possibilities. Empty input
    separates quantifiers. A failure followed by a hit distinguishes a
    maximal prefix from a run that can start later. -/
private def tripleQuestion (inputs : List (List Int)) (options : List Operation) : List Int :=
  let uniform := bestProbe options inputs
  if (options.map (·.answer uniform 0)).eraseDups.length > 1 then uniform
  else bestProbe options [[], [0,0,1], [0,0,-1], [0,1,1], [1,0,0]]

def neighborQuestion := tripleQuestion [[0,0,0], [0,1,2], [2,1,0]]

def inferNeighbors (file : Option String) : IO Json :=
  inferNamed file "--infer-neighbors" neighborModes (fun left => (neighborQuestion left, 0))

/-- Opposite signs distinguish allowing an empty subarray from requiring
    one element. Sums of ±6 also separate subarrays from single values,
    positions, flags, runs and counts on the same triples. -/
def sliceUniform : List (List Int) := [[0,0,0], [1,2,3], [-1,-2,-3]]

def sliceQuestion := tripleQuestion sliceUniform

/-- An offline oracle can label all six inputs in one batch. The three
    rotations distinguish positions and runs that agree on uniform steps. -/
def sliceInputs : List (List Int) :=
  sliceUniform ++ [[0,0,1], [0,1,0], [1,0,0]]

/-- Four alternating sums (-1, 7, -1, 7) separate every window answer.
    The running total crosses the threshold without ever equaling it. -/
def keyedFirst : List Int × Int := ([-10,9,-2,1,6], 2)

/-- Sorted data separates the search bounds. The running total stays
    at the key for three steps, then departs. The negative width excludes windows. -/
def keyedSecond : List Int × Int := ([-2,0,0,1], -2)

/-- A width-one slide meets zero both after a rise and after a fall. -/
def keyedThird : List Int × Int := ([0,1,-1,-2,2], 1)

def keyedInputs := [keyedFirst, keyedSecond, keyedThird]

def keyedQuestion (options : List Operation) : List Int × Int :=
  let score := fun (p : List Int × Int) => worstGroup (options.map (·.answer p.1 p.2))
  let best := if score keyedFirst ≤ score keyedSecond then keyedFirst else keyedSecond
  if score best ≤ score keyedThird then best else keyedThird

def subarrayInputs : List (List Int) := [[-3,-1], [1]]

inductive NamedInterview where
  | slice | keyed | subarray | excursion | window | windowFirst | distance | crossing

private def NamedInterview.modes : NamedInterview → List Operation
  | .slice => sliceModes
  | .subarray => subarrayModes
  | .excursion => balances ++ excursions
  | .window => windows
  | .windowFirst => windowFirsts
  | .distance => distances
  | .crossing => crossings
  | .keyed => keyedModes

private def NamedInterview.describe (kind : NamedInterview) (file : Option String)
    (samples : List Sample) (options : List Operation) : Json := Id.run do
  let (flag, probe, batch) : String × (List Operation → List Int × Int) × Json := match kind with
    | .crossing => ("--infer-crossing", fun left => (bestProbe left (crossingInputs.map Prod.fst), 0),
        toJson (crossingInputs.map fun p => obj [("xs",toJson p.1), ("key",toJson p.2)]))
    | .distance => ("--infer-distance", fun (_ : List Operation) => distanceProbe, Json.null)
    | .windowFirst => ("--infer-window-first", fun left => (bestProbe left (windowFirstInputs.map Prod.fst) 1, 1),
        toJson (windowFirstInputs.map fun p => obj [("xs",toJson p.1), ("key",toJson p.2)]))
    | .window => ("--infer-window", fun (_ : List Operation) => windowProbe, Json.null)
    | .excursion => ("--infer-excursion", fun (_ : List Operation) => excursionProbe, Json.null)
    | .subarray => ("--infer-subarray", fun left => (bestProbe left subarrayInputs, 0), toJson subarrayInputs)
    | .slice => ("--infer-slice", fun left => (sliceQuestion left, 0), toJson sliceInputs)
    | .keyed => ("--infer-keyed", keyedQuestion, toJson (keyedInputs.map fun p =>
        obj [("xs",toJson p.1), ("key",toJson p.2)]))
  let report := describeNamed file flag kind.modes probe samples options
  if options.length == 1 || batch.isNull then return report
  return report.setObjVal! "batchInputs" batch

def NamedInterview.inferRows (kind : NamedInterview) (file : Option String) (data : Array Json) :
    IO (Json × Option Intent) := do
  let (samples, options) ← narrowNamed data kind.modes
  let intent : Option Intent := match options with
    | [op] => some ⟨op,samples⟩
    | _ => none
  return (kind.describe file samples options,intent)

def NamedInterview.infer (kind : NamedInterview) (file : Option String) : IO Json := do
  return (← kind.inferRows file (← readExampleRows file)).1

/-- Resolve from the requirements before inspecting a C++ implementation.
    On ambiguity, return the same question as spec without writing a project. -/
def NamedInterview.resolve (kind : NamedInterview) (file : Option String) : IO (Option Intent) := do
  let (samples, options) ← narrowNamed (← readExampleRows file) kind.modes
  let [chosen] := options
    | reject "ambiguous_contract" "Several contracts match. No files generated."
        (pairs (without (kind.describe file samples options) ["status"]))
  return some ⟨chosen, samples⟩

private def choices (options : List Kind) :=
  [("candidates",toJson (options.map Kind.name)), ("question",question options),
   ("next",js "Add the intended answer (replace a redundant example at the 32-row limit) or choose --contract when generating. Null excludes this input from the domain.")]

private def checkExplicit (op : Operation) (samples : List Sample) : IO Unit := do
  if let .named kind := op then
    discard (compatible [kind] samples)
    return
  for (row, i) in samples.zipIdx do
    let predicted := op.answer row.xs row.key
    if row.expected != predicted then
      reject "inconsistent" s!"Example {i} disagrees with {op.name}"
        [("index",toJson i), ("expected",toJson row.expected),
         ("predictions",.arr #[explainPrediction op row
           (obj [("name",js op.name),("result",toJson predicted)])])]

private inductive FilterMode where
  | scan (mode : Scan)
  | index (kind : CountWhere.IndexKind)
  | sum
  deriving BEq

private def FilterMode.comparisonClass : FilterMode → FilterMode
  | .scan mode => .scan mode.comparisonClass
  | mode => mode

private structure Hypothesis where
  mode : FilterMode
  clauses : List CountWhere.Clause

private def Hypothesis.operation (h : Hypothesis) : Operation :=
  match h.mode with
  | .scan scan => .filtered scan h.clauses
  | .index .first => .indexWhere h.clauses
  | .index .last => .lastIndexWhere h.clauses
  | .sum => .sumWhere h.clauses

private def Hypothesis.predict (h : Hypothesis) (xs : List Int) (key : Int) : Option Int :=
  h.operation.answer xs key

private def Hypothesis.review (h : Hypothesis) : Json :=
  match h.mode with
  | .scan scan => CountWhere.review h.clauses scan
  | .index kind => CountWhere.review h.clauses .find (indexWhere := some kind)
  | .sum => CountWhere.review h.clauses (sumWhere := true)

private def Hypothesis.arguments (h : Hypothesis) (file : Option String) : List String :=
  ["--" ++ h.operation.name, CountWhere.encode h.clauses] ++ file.toList.flatMap (fun f => ["--examples",f])

/-- FilterCoverage proves singleton coverage within each class, including
    complementary first-hit and prefix filters, and all partial sums.
    Keep the original unbounded Lean spec separate. -/
private def aliasReview (left : List Hypothesis) (file : Option String) : Option Json := do
  let first :: rest := left | none
  for h in rest do
    guard (h.mode.comparisonClass == first.mode.comparisonClass)
    let pairs := CountWhere.probes (first.clauses ++ h.clauses)
    guard ((pairs.find? fun (x,k) => first.predict [x] k != h.predict [x] k).isNone)
  -- Within each mode, hypotheses enumerates single comparisons first.
  return obj [("name",js first.operation.name),("filter",js (CountWhere.encode first.clauses)),
    ("arguments",toJson (first.arguments file)),("alternatives",toJson rest.length)]

private def sumGroups (values : List Int) (edges : List (Int × Int)) : List (List Int × Int) :=
  (edges.map Prod.snd).eraseDups.flatMap fun k =>
    let near := ([k, k-1, k+1] ++ values.flatMap fun v => [v, v-1, v+1]).eraseDups
    let xs := near.filter fun x => x != 0 && -2147483648 ≤ x && x ≤ 2147483647
    -- Distinct powers of two with alternating signs give different
    -- sums for all subsets, including the empty one.
    let coded := [-1,2,-4,8,-16,32]
    [(xs,k), (coded,k), (coded.map (-·),k)]

/-- Visit both sides of every comparison boundary. Repeating the low
    endpoint can distinguish counts, positions and runs in the same
    question. At most four literals and the key give 3 × 5 + 1 entries. -/
private def boundaryRuns (values : List Int) (edges : List (Int × Int)) : List (List Int × Int) :=
  (edges.map Prod.snd).eraseDups.flatMap fun k =>
    let xs := ((k :: values).flatMap fun v => [v-1,v,v+1]).eraseDups
    let ordered := (xs.filter fun x => -2147483648 ≤ x && x ≤ 2147483647).mergeSort
    match ordered with
    | [] => []
    | x :: _ => [(ordered,k), (ordered ++ [x],k), (x :: ordered.reverse,k)]

/-- Pick the smallest worst-case group, then the shortest input.
    Each nullable answer has its own group. A null answer excludes
    the call from the domain, including on an intermediate overflow. -/
private def bestQuestion (options : List Hypothesis) (inputs : List (List Int × Int))
    (hasSum : Bool) : Json := Id.run do
  let mut best := options.length
  let mut size := 0
  let mut result := Json.null
  for (xs,key) in inputs do
    let results := options.map (·.predict xs key)
    let distinct := results.eraseDups
    -- Preserve ascending order for bounded scans and first occurrence
    -- order for interviews that include signed sums and exclusions.
    let outputs := if hasSum then distinct else distinct.mergeSort (fun a b => compare a b != .gt)
    let groups := outputs.map fun n => (n, results.count n)
    let worst := groups.foldl (fun m g => max m g.2) 0
    if worst > best || (worst == best && xs.length ≥ size) then continue
    let answers := groups.map fun (n,count) =>
      obj [("expected",toJson n),("remaining",toJson count)]
    result := obj [("xs",toJson xs),("key",toJson key),("answers",toJson answers),
                   ("maxRemaining",toJson worst)]
    best := worst
    size := xs.length
    if best == 1 && size ≤ 1 then break
  return result

private def sumQuestion (values : List Int) (filters : List (List CountWhere.Clause)) : Json :=
  let edges := CountWhere.probes (values.map fun x => ⟨.eq, .literal x⟩)
  let singles := edges.map fun (x,k) => ([x],k)
  bestQuestion (filters.map (Hypothesis.mk .sum)) (singles ++ sumGroups values edges) true

/-- Compare hypotheses on signed boundary values. Trying both orders of
    a mixed pair distinguishes searches that agree on every singleton.
    Compare all run lengths on a single mixed stretch when possible. -/
private def filterQuestion (values : List Int) (options : List Hypothesis) (joint : Bool) : Json := Id.run do
  let hasSum := options.any (·.mode == .sum)
  if hasSum && options.all (·.mode == .sum) then
    return sumQuestion values (options.map (·.clauses))
  let edges := CountWhere.probes (values.map fun x => ⟨.eq, .literal x⟩)
  let singles := edges.map fun (x,k) => ([x],k)
  let pairs := if !joint then [] else edges.flatMap fun (x,k) =>
    let others := ([k, k-1, k+1, x-1, x+1, 0, -2147483648, 2147483647] ++ values).eraseDups
    let ys := others.filter fun y => y != x && -2147483648 ≤ y && y ≤ 2147483647
    ys.flatMap fun y => [([x,y],k), ([y,x],k)]
  let runs := if options.any (·.mode == .scan .longest) then
      pairs.filterMap fun (xs,k) => match xs with
        | [x,y] => some ([x,y,x],k)
        | _ => none
    else []
  -- With x a miss and y a hit, this one input gives four different
  -- answers for prefix, suffix, longest run and count (0, 1, 2, 3).
  let stretches := if options.any (fun h => h.mode == .scan .leading || h.mode == .scan .trailing) then
      pairs.filterMap fun (xs,k) => match xs with
        | [x,y] => some ([x,y,y,x,y],k)
        | _ => none
    else []
  -- Empty input separates any from all and the two miss conventions.
  let hasLast := options.any (·.mode == .index .last)
  let hasIndex := hasLast || options.any (·.mode == .index .first)
  let repeatHits := hasLast || (options.any (·.mode == .scan .anyHit) && options.any (·.mode == .scan .count))
  let duplicates := if repeatHits then edges.map fun (x,k) => ([x,x],k) else []
  let empty := if hasIndex || options.any (fun h => (flagScans.map FilterMode.scan).contains h.mode)
    then [([], 0)] else []
  let totals := if hasSum then boundaryRuns values edges ++ sumGroups values edges else []
  return bestQuestion options (empty ++ singles ++ duplicates ++ pairs ++ runs ++ stretches ++ totals) hasSum

inductive FilterFamily where
  | count | scan | flag | search | index | run | combined
  deriving BEq

/-- Inference never authorizes a statement. Return explicit arguments for
    review even when only one combination of operation and filter remains. -/
def inferFilters (text : String) (file : Option String) (family : FilterFamily) : IO Json := do
  let values ← match CountWhere.literals text with
    | .ok xs => pure xs
    | .error message => reject "invalid_input" message
  let samples ← readSamples file (family == .search || family == .index || family == .combined)
  let filters := CountWhere.hypotheses values
  let joint := family != .count
  let modes : List FilterMode := match family with
    | .count => [.scan .count]
    | .scan => positionScans.map .scan
    | .flag => flagScans.map .scan
    | .run => runScans.map .scan
    | .search => [.scan .find, .index .first]
    | .index => [.index .first, .index .last]
    | .combined => scans.map .scan ++ [.index .first, .index .last, .sum]
  let all := modes.flatMap fun scan => filters.map (Hypothesis.mk scan)
  let mut left := all
  for (row,i) in samples.zipIdx do
    let predictRow := fun (h : Hypothesis) => h.predict row.xs row.key
    let rest := left.filter fun h => predictRow h == row.expected
    if rest.isEmpty then
      let field := if joint then "possibleResults" else "possibleCounts"
      reject "inconsistent" s!"Example {i} rules out every remaining candidate. Check the examples or widen the family."
        [("index",toJson i),("expected",toJson row.expected),(field,toJson (left.map predictRow).eraseDups)]
    left := rest
  let candidates := if joint then
      ("scans",toJson (left.map fun h =>
        obj [("name",js h.operation.name), ("filter",js (CountWhere.encode h.clauses))]))
    else ("filters",toJson (left.map fun h => CountWhere.encode h.clauses))
  let base := status "suggestions" [("examples",toJson samples.length), ("literals",toJson values),
    ("considered",toJson all.length),candidates]
  if let [chosen] := left then
    let encoded := CountWhere.encode chosen.clauses
    let args := chosen.arguments file
    let extra := if joint then [] else [("countWhere",js encoded)]
    let reviewed := withExclusions chosen.operation samples (base.mergeObj chosen.review)
    return reviewed.mergeObj (obj (extra ++ [
      ("domain", js chosen.operation.domain),
      ("decision",js "unique"),("arguments",toJson args),
      ("objective",js chosen.operation.objective),
      ("next",js "One candidate remains in the requested family. Review it before using the arguments with start --preview.")]))
  let q := filterQuestion values left joint
  if q.isNull then
    if let some review := aliasReview left file then
      return base.mergeObj (obj [("decision",js "ambiguous"),("question",Json.null),
        ("int32Aliases",review),
        ("next",js "All remaining filters agree for signed 32-bit elements and keys. Review the proposed spelling and the full Lean domain before using it.")])
  let next := if q.isNull then "No separating probe found. Review the remaining candidates explicitly."
    else "Answer from the requirement and rerun with the updated examples."
  return base.mergeObj (obj [("decision",js "ambiguous"),("question",q),("next",js next)])

def inferSum (text : String) (file : Option String) : IO Json := do
  let values ← match CountWhere.literals text with
    | .ok xs => pure xs
    | .error message => reject "invalid_input" message
  let samples ← readSamples file true
  let all := CountWhere.hypotheses values
  let mut left := all
  for (row,i) in samples.zipIdx do
    let predictRow := fun cs => CountWhere.sumAnswer? cs row.xs row.key
    let rest := left.filter fun cs => predictRow cs == row.expected
    if rest.isEmpty then
      reject "inconsistent" s!"Example {i} rules out every sum filter. Check the domain, key and literals."
        [("index",toJson i), ("expected",toJson row.expected),
         ("possibleResults",toJson (left.map predictRow).eraseDups)]
    left := rest
  let base := status "suggestions" [("examples",toJson samples.length), ("literals",toJson values),
    ("family",js "sum-where"), ("considered",toJson all.length),
    ("filters",toJson (left.map CountWhere.encode))]
  let first :: rest := left | reject "inconsistent" "No sum filters remain"
  let encoded := CountWhere.encode first
  let args := ["--sum-where",encoded] ++ file.toList.flatMap (fun f => ["--examples",f])
  if rest.isEmpty then
    let op := Operation.sumWhere first
    let selected := withExclusions op samples base
    return (selected.mergeObj (CountWhere.review first (sumWhere := true))).mergeObj (obj [
      ("decision",js "unique"), ("arguments",toJson args), ("sumWhere",js encoded),
      ("domain",js op.domain), ("objective",js op.objective),
      ("next",js "Review the inferred sum and its exclusions before using the arguments with start --preview.")])
  let q := sumQuestion values left
  if q.isNull && rest.all (CountWhere.sameSum first) then
    let alias := obj [("name",js "sum-where"), ("filter",js encoded),
      ("arguments",toJson args), ("alternatives",toJson rest.length)]
    return base.mergeObj (obj [("decision",js "ambiguous"), ("question",Json.null),
      ("int32Aliases",alias),
      ("next",js "All remaining sums agree at every prefix on signed inputs. Review the proposed filter.")])
  return base.mergeObj (obj [("decision",js "ambiguous"), ("question",q),
    ("next",js "Answer from the requirement and rerun --infer-sum with the updated examples.")])

def suggest (file : Option String) (op : Option Operation := none) : IO Json := do
  let samples ← readSamples file (op.any (·.signed)) (op.any (!·.requiresKey))
  if let some chosen := op then
    checkExplicit chosen samples
    let base := status "suggestions" [("decision",js "explicit"), ("examples",toJson samples.length),
      ("domain",js chosen.domain), ("objective",js chosen.objective), ("candidates",toJson [chosen.name]),
      ("next",js "Review the domain, objective and examples before using start --preview.")]
    let base := chosen.withKeyRole base
    match chosen with
    | .filtered scan clauses => return base.mergeObj (CountWhere.review clauses scan)
    | .indexWhere cs => return base.mergeObj (CountWhere.review cs .find (indexWhere := some .first))
    | .lastIndexWhere cs => return base.mergeObj (CountWhere.review cs .find (indexWhere := some .last))
    | .sumWhere cs =>
      return (withExclusions chosen samples base).mergeObj (CountWhere.review cs (sumWhere := true))
    | .records _ | .transition _ | .extremum _ | .arithmetic _ | .excursion _ | .distance _ | .crossing _ | .window _ | .adjacent .. | .order .. | .pairCount _ | .pairRun _ | .argExtremum _ | .unseeded _ | .subarray .. =>
      let rows := chosen.orderProbes.map fun (xs,k) =>
        let row := obj [("xs",toJson xs),("expected",toJson (chosen.answer xs k))]
        if chosen.requiresKey then row.setObjVal! "key" (toJson k) else row
      let base := Intent.explainOrder ⟨chosen, samples⟩ base
      return (withExclusions chosen samples base).setObjVal! "suggestedExamples" (toJson rows)
    | .named _ => return base
  let options ← compatible kinds samples
  let fields := if let [kind] := options then
      [("decision",js "unique"),("candidates",toJson [kind.name]),("objective",js kind.objective),
       ("keyRole",js "comparison"),
       ("next",js s!"Review {kind.name} with theseus start --preview and the same examples.")]
    else ("decision",js "ambiguous") :: choices options
  return status "suggestions" (("examples",toJson samples.length) :: fields)

def resolve (op : Option Operation) (file : Option String) : IO (Option Intent) := do
  if op.isNone && file.isNone then return none
  let samples ← readSamples file (op.any (·.signed)) (op.any (!·.requiresKey))
  if let some chosen := op then
    checkExplicit chosen samples
    return some ⟨chosen, samples⟩
  let options ← compatible kinds samples
  let [chosen] := options
    | reject "ambiguous_contract" "Several contracts match. No files generated." (choices options)
  return some ⟨.named chosen,samples⟩

end Theseus.Terminal.Query
