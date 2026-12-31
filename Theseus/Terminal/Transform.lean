import Theseus.Framework.MutableFlow
import Theseus.Framework.TransformCheck
import Theseus.Framework.PairCoverage
import Theseus.Framework.TransformUpdate
import Theseus.Terminal.Query

/-! Mutable calls return ownership of the updated slice. Their postconditions
    and proof boundary are separate from the read-only query protocol. -/
namespace Theseus.Terminal
open Lean Framework.Buffer

/-- The same predicate may select a stable prefix or split a permutation. -/
inductive TransformMode where
  | compact | partition
  deriving BEq

inductive Transform where
  | reverse | sort012 | keyed (mode : TransformMode) (op : Query.CountWhere.Op)
  | mapped (op : Mutable.MapOp)
  | update (op : Mutable.UpdateOp)
  deriving BEq

/-- A scalar input need not imply a returned boundary. -/
inductive Transform.Response where
  | plain
  | write (key : Int)
  | boundary (key : Int) (n : Nat)
  deriving BEq

def Transform.Response.key? : Transform.Response → Option Int
  | .plain => none
  | .write k | .boundary k _ => some k

def Transform.Response.hasBoundary : Transform.Response → Bool
  | .boundary .. => true
  | _ => false

structure Transform.Sample where
  xs : List Int
  after : List Int
  result : Transform.Response

inductive Selection where
  | draft
  | query (intent : Query.Intent)
  | transform (kind : Transform) (samples : List Transform.Sample)

namespace Transform

/-- Each comparison picks a different set. Every compaction changes
    multiplicities, separating it from the partition with the same test. -/
def probe : List Int := [1,0,2,1]
def probeKey : Int := 1
def plainProbe : List Int := [0,2,1]
def updateKey : Int := 2
def updateProbe : List Int := [1,3,4]
def updateEffectProbe : List Int := [1,3,2,4]

/-- The shared interview input must be legal for sort-012. Once we know
    the objective, exercise the negative branch of rectification too. -/
def searchValues : Transform → List Int
  | .mapped .rectify => [-1,0,1]
  | _ => [0,1,2]

def all : List Transform :=
  [.reverse, .sort012, .keyed .compact .ne, .keyed .compact .eq,
   .keyed .partition .lt, .keyed .partition .le, .keyed .partition .gt, .keyed .partition .ge,
   .keyed .compact .lt, .keyed .compact .le, .keyed .compact .gt, .keyed .compact .ge,
   .keyed .partition .eq, .keyed .partition .ne,
   .mapped .delay, .mapped .rotateLeft, .mapped .rectify, .mapped .numberRows, .mapped .reflect,
   .mapped .pairMin, .mapped .pairMax, .mapped .markRise, .mapped .markFall,
   .mapped .markChange, .mapped .markEqual,
   .update .zeroPrefix, .update .zeroSuffix, .update .indexPrefix, .update .indexSuffix,
   .update .fill, .update .zeroKey, .update .classify, .update .clampMin, .update .clampMax]

def name : Transform → String
  | .reverse => "reverse"
  | .sort012 => "sort-012"
  | .keyed .compact .ne => "remove-key"
  | .keyed .compact .eq => "keep-key"
  | .keyed .partition .lt => "partition-lt"
  | .keyed .partition .le => "partition-le"
  | .keyed .partition .gt => "partition-gt"
  | .keyed .partition .ge => "partition-ge"
  | .keyed .compact .lt => "keep-lt"
  | .keyed .compact .le => "keep-le"
  | .keyed .compact .gt => "keep-gt"
  | .keyed .compact .ge => "keep-ge"
  | .keyed .partition .eq => "partition-eq"
  | .keyed .partition .ne => "partition-ne"
  | .mapped .delay => "delay"
  | .mapped .rotateLeft => "rotate-left"
  | .mapped .rectify => "rectify"
  | .mapped .numberRows => "number-rows"
  | .mapped .reflect => "reflect"
  | .mapped .pairMin => "pair-min"
  | .mapped .pairMax => "pair-max"
  | .mapped .markRise => "mark-rise"
  | .mapped .markFall => "mark-fall"
  | .mapped .markChange => "mark-change"
  | .mapped .markEqual => "mark-equal"
  | .update .zeroPrefix => "zero-prefix"
  | .update .zeroSuffix => "zero-suffix"
  | .update .indexPrefix => "index-prefix"
  | .update .indexSuffix => "index-suffix"
  | .update .fill => "fill"
  | .update .zeroKey => "zero-key"
  | .update .classify => "classify"
  | .update .clampMin => "clamp-min"
  | .update .clampMax => "clamp-max"

/-- Use constructor names from this closed enumeration in generated Lean. -/
def mapId : Mutable.MapOp → String
  | .delay => ".delay"
  | .rotateLeft => ".rotateLeft"
  | .rectify => ".rectify"
  | .numberRows => ".numberRows"
  | .reflect => ".reflect"
  | .pairMin => ".pairMin"
  | .pairMax => ".pairMax"
  | .markRise => ".markRise"
  | .markFall => ".markFall"
  | .markChange => ".markChange"
  | .markEqual => ".markEqual"

def updateId : Mutable.UpdateOp → String
  | .zeroPrefix => ".zeroPrefix"
  | .zeroSuffix => ".zeroSuffix"
  | .indexPrefix => ".indexPrefix"
  | .indexSuffix => ".indexSuffix"
  | .fill => ".fill"
  | .zeroKey => ".zeroKey"
  | .classify => ".classify"
  | .clampMin => ".clampMin"
  | .clampMax => ".clampMax"

def voidUpdate : Transform → String
  | .mapped op => s!"(MapOp.output {mapId op})"
  | .sort012 => "arranged"
  | .reverse => "List.reverse"
  | .keyed .. | .update _ => ""

def parse (s : String) : IO Transform := do
  let some kind := all.find? (·.name == s)
    | reject "invalid_input" s!"Use --transform with one of {String.intercalate ", " (all.map name)}."
  return kind

def isKeyed : Transform → Bool
  | .update _ => true
  | .keyed _ _ => true
  | _ => false

def returnsBoundary : Transform → Bool
  | .keyed _ _ => true
  | _ => false

def frame : Transform → String
  | .update .zeroPrefix | .update .indexPrefix => "(fun _ k j => (j : Int) < k)"
  | .update .zeroSuffix | .update .indexSuffix => "(fun _ k j => k ≤ (j : Int))"
  | .update .zeroKey => "(fun xs k j => cell xs j = k)"
  | .update .clampMin => "(fun xs k j => cell xs j < k)"
  | .update .clampMax => "(fun xs k j => k < cell xs j)"
  | _ => "allCells"

/-- Each detector has a read-only query counting the marked pairs.
    The query compares the right operand to the left one. -/
def pairRule? : Transform → Option (Query.CountWhere.Op × String)
  | .mapped .markRise => some (.gt, "count_rises")
  | .mapped .markFall => some (.lt, "count_falls")
  | .mapped .markChange => some (.ne, "count_changes")
  | .mapped .markEqual => some (.eq, "count_repeats")
  | _ => none

def metadata (kind : Transform) : List (String × Json) :=
  let role := match kind with
    | .update .zeroPrefix | .update .zeroSuffix | .update .indexPrefix | .update .indexSuffix => "limit"
    | .update .clampMin | .update .clampMax => "limit"
    | .update .fill => "value"
    | _ => "comparison"
  [("modifies",js kind.frame), ("returnsBoundary",toJson kind.returnsBoundary)] ++
    (if kind.isKeyed then [("keyRole",js role)] else []) ++
    kind.pairRule?.toList.map fun (op,_) => ("countContract",js (Query.CountWhere.pairCountName op))

def selects : Query.CountWhere.Op → Int → Int → Bool
  | .ne, k, x => decide (x ≠ k)
  | .eq, k, x => decide (x = k)
  | .lt, k, x => decide (x < k)
  | .le, k, x => decide (x ≤ k)
  | .gt, k, x => decide (k < x)
  | .ge, k, x => decide (k ≤ x)

def compacts (mode : TransformMode) : Bool := mode == .compact

/-- A partition can have many valid outputs. Test the relation directly. -/
def accepts (kind : Transform) (sample : Sample) : Bool :=
  match kind, sample.result with
  | .update op, .write k => sample.after == op.output sample.xs k
  | .mapped op, .plain => sample.after == op.output sample.xs
  | .reverse, .plain => sample.after == sample.xs.reverse
  | .sort012, .plain => sample.xs.all (fun x => 0 ≤ x && x ≤ 2) &&
      sample.after == sample.xs.mergeSort (fun x y => decide (x ≤ y))
  | .keyed mode op, .boundary k n =>
    let check := if compacts mode then Mutable.matchesCompact else Mutable.matchesSplit
    check (selects op k) sample.xs sample.after n
  | _, _ => false

/-- Keep each specified return value fixed. An unordered partition can
    admit the original array even when the displayed example rearranges it. -/
def unchangedAllowed (kind : Transform) (samples : List Sample) : Bool :=
  samples.all fun s => kind.accepts {s with after := s.xs}

private def comparisonName : Ordering → String
  | .lt => "rise"
  | .eq => "tie"
  | .gt => "fall"

private def gaps (samples : List Sample) : List Ordering :=
  Mutable.PairCoverage.missing (samples.map Sample.xs)

def exampleMetadata (kind : Transform) (samples : List Sample) : List (String × Json) :=
  if samples.isEmpty then [] else
    [("unchangedAllowed",toJson (kind.unchangedAllowed samples))] ++
    if kind.pairRule?.isSome then [("missingComparisons",toJson ((gaps samples).map comparisonName))]
    else []

def comparison (op : Query.CountWhere.Op) (key : String := "k") : String :=
  match op with
  | .ne => s!"x ≠ {key}"
  | .eq => s!"x = {key}"
  | .lt => s!"x < {key}"
  | .le => s!"x ≤ {key}"
  | .gt => s!"{key} < x"
  | .ge => s!"{key} ≤ x"

private def opposite : Query.CountWhere.Op → Query.CountWhere.Op
  | .ne => .eq
  | .eq => .ne
  | .lt => .ge
  | .le => .gt
  | .gt => .le
  | .ge => .lt

/-- Normalize the predicate on the right side of a partition in both
    example proofs and negative witnesses. -/
def splitRules (op : Query.CountWhere.Op) : String :=
  let complement := match op with
    | .eq | .ne => "ne_eq, Decidable.not_not"
    | _ => "Int.not_lt, Int.not_le"
  "Each, decide_eq_true_eq, decide_eq_false_iff_not, " ++ complement

def description : Transform → String
  | .update .zeroPrefix => "Zero cells with index j < k and preserve all others. Return void."
  | .update .zeroSuffix => "Zero cells with index j ≥ k and preserve all others. Return void."
  | .update .indexPrefix => "Write the zero-based index j where j < k and preserve all other cells. Return void."
  | .update .indexSuffix => "Write the zero-based index j where j ≥ k and preserve all other cells. Return void."
  | .update .clampMin => "Raise values below k to k and preserve all others. Return void."
  | .update .clampMax => "Lower values above k to k and preserve all others. Return void."
  | .update .zeroKey => "Zero cells originally equal to k and preserve all others. Return void."
  | .update .fill => "Set every cell to k and return void."
  | .update .classify => "Write 0 for values below k and 1 for all other values. Return void."
  | .mapped .delay => "Shift right one cell, keeping the first value and dropping the last."
  | .mapped .rotateLeft => "Rotate the slice one cell to the left, moving the first value to the end."
  | .mapped .rectify => "Replace negative elements with zero and preserve all other values."
  | .mapped .numberRows => "Write consecutive row numbers from 1 through the slice length."
  | .mapped .reflect => "Copy the first half onto the reversed second half. Preserve the middle cell."
  | .mapped .pairMin => "Keep the smaller of each neighboring pair in its left cell. Preserve the last value."
  | .mapped .pairMax => "Keep the larger of each neighboring pair in its left cell. Preserve the last value."
  | .mapped .markRise => "Mark strict increases with 1 at the left index, otherwise 0. End with 0 for nonempty input."
  | .mapped .markFall => "Mark strict decreases with 1 at the left index, otherwise 0. End with 0 for nonempty input."
  | .mapped .markChange => "Mark different neighbors with 1 at the left index, otherwise 0. End with 0 for nonempty input."
  | .mapped .markEqual => "Mark equal neighbors with 1 at the left index, otherwise 0. End with 0 for nonempty input."
  | .reverse => "Reverse the entire slice in place and return void."
  | .sort012 => "Sort a slice of zeros, ones and twos in ascending order, preserving multiplicities. Return void."
  | .keyed mode op =>
    if compacts mode then
      s!"Keep elements satisfying {comparison op} in input order. Return their count and preserve the original cells beyond the prefix."
    else
      s!"Return the split. Preserve the multiset, with {comparison op} before the split and {comparison (opposite op)} after it. No stability guarantee."

private def inputName : Transform → String
  | .update .classify | .update .zeroKey | .update .clampMin | .update .clampMax => "xs"
  | .update _ | .mapped .numberRows => "_"
  | _ => "xs"

private def post : Transform → String
  | .update op =>
    let condition := match op with
      | .zeroPrefix => "(j : Int) < k → x = 0"
      | .zeroSuffix => "k ≤ (j : Int) → x = 0"
      | .indexPrefix => "(j : Int) < k → x = j"
      | .indexSuffix => "k ≤ (j : Int) → x = j"
      | .zeroKey => "cell xs j = k → x = 0"
      | .clampMin => "cell xs j < k → x = k"
      | .clampMax => "k < cell xs j → x = k"
      | .fill => "x = k"
      | .classify => "(cell xs j < k → x = 0) ∧ (k ≤ cell xs j → x = 1)"
    let j := if op == .fill then "_" else "j"
    s!"v = .unit ∧ Each a (fun {j} x => {condition})"
  | .mapped op =>
    let condition := match op with
      | .delay => "x = cell xs (j - 1)"
      | .rotateLeft => "(j + 1 < xs.length → x = cell xs (j + 1)) ∧ (j + 1 = xs.length → x = cell xs 0)"
      | .rectify => "x = max 0 (cell xs j)"
      | .numberRows => "x = (j : Int) + 1"
      | .reflect =>
        "(j + j < xs.length → x = cell xs j) ∧ (xs.length ≤ j + j → x = cell xs (xs.length - 1 - j))"
      | .pairMin =>
        "(j + 1 < xs.length → x = min (cell xs j) (cell xs (j + 1))) ∧ (j + 1 = xs.length → x = cell xs j)"
      | .pairMax =>
        "(j + 1 < xs.length → x = max (cell xs j) (cell xs (j + 1))) ∧ (j + 1 = xs.length → x = cell xs j)"
      | .markRise =>
        "(j + 1 < xs.length → ((cell xs j < cell xs (j + 1) → x = 1) ∧ (cell xs (j + 1) ≤ cell xs j → x = 0))) ∧ (j + 1 = xs.length → x = 0)"
      | .markFall =>
        "(j + 1 < xs.length → ((cell xs (j + 1) < cell xs j → x = 1) ∧ (cell xs j ≤ cell xs (j + 1) → x = 0))) ∧ (j + 1 = xs.length → x = 0)"
      | .markChange =>
        "(j + 1 < xs.length → ((cell xs j ≠ cell xs (j + 1) → x = 1) ∧ (cell xs j = cell xs (j + 1) → x = 0))) ∧ (j + 1 = xs.length → x = 0)"
      | .markEqual =>
        "(j + 1 < xs.length → ((cell xs j = cell xs (j + 1) → x = 1) ∧ (cell xs j ≠ cell xs (j + 1) → x = 0))) ∧ (j + 1 = xs.length → x = 0)"
    s!"v = .unit ∧ Each a (fun j x => {condition})"
  | .reverse => "v = .unit ∧ a = xs.reverse"
  | .sort012 => "v = .unit ∧ a.Perm xs ∧ a.Pairwise (· ≤ ·)"
  | .keyed mode op => if compacts mode then
      s!"∃ w : Nat, v = .num w ∧ w ≤ xs.length ∧
    a.take w = xs.filter (fun x => decide ({comparison op})) ∧
    Each a (fun j x => w ≤ j → x = cell xs j)"
    else
      s!"∃ r : Nat, v = .num r ∧ r ≤ xs.length ∧ a.Perm xs ∧
    Each a (fun j x => (j < r → {comparison op}) ∧ (r ≤ j → {comparison (opposite op)}))"

def domain : Transform → String
  | .sort012 => "xs.length ≤ 2147483647 ∧ Mutable.Elements xs (fun x => 0 ≤ x ∧ x ≤ 2)"
  | _ => "xs.length ≤ 2147483647"

/-- Check each parsed example against the author-facing objective in Lean.
    For a partition the evidence is a legal output, without imposing a
    particular order on either side of the split. -/
private def sampleText (kind : Transform) (s : Sample) (i : Nat) : String :=
  let xs := (toJson s.xs).compress
  let ys := (toJson s.after).compress
  let start := s!"\n\ntheorem Audit.sample{i} : allowed {xs}"
  match kind, s.result with
  | .update op, .write k =>
    start ++ s!" ({k}) ∧
    ({ys} : List Int).length = ({xs} : List Int).length ∧
    outside {kind.frame} {xs} ({k}) {ys} ∧
    objective {xs} ({k}) {ys} .unit := by
  have len : ({ys} : List Int).length = ({xs} : List Int).length := by decide
  have h := (UpdateOp.output_iff {updateId op} (k := ({k})) len).mpr (by decide)
  exact ⟨by unfold allowed; decide, len, h.1, rfl, h.2⟩"
  | .reverse, .plain | .mapped _, .plain =>
    start ++ s!" ∧ ({ys} : List Int) = {kind.voidUpdate} {xs} := by
  unfold allowed
  decide"
  | .sort012, .plain =>
    start ++ s!" ∧ {ys} = arranged {xs} := by
  refine ⟨by simp [allowed, Mutable.Elements], ?_⟩
  exact arranged_unique (by decide) (by decide)"
  | .keyed mode op, .boundary k n =>
    let p := comparison op s!"({k} : Int)"
    let goal := start ++ s!" ({k}) ∧
    ({ys} : List Int).length = ({xs} : List Int).length ∧
    objective {xs} ({k}) {ys} (.num {n}) := by"
    let args := s!"(fun x => decide ({p})) {xs} {ys} {n} = true by decide"
    if compacts mode then
      goal ++ s!"
  have h := compact_iff.mp (show matchesCompact {args})
  exact ⟨by unfold allowed; decide, h.1, {n}, rfl, h.2⟩"
    else
      goal ++ s!"
  have h := split_iff.mp (show matchesSplit {args})
  refine ⟨by unfold allowed; decide, h.1, {n}, rfl, h.2.1, h.2.2.1, ?_⟩
  simpa only [{splitRules op}] using h.2.2.2"
  | _, _ => ""

/-- The query bridge concerns the mathematical output. Proving the actual
    C++ implementation still requires App.result. -/
private def pairLemmas (kind : Transform) (samples : List Sample) : String := Id.run do
  let some (op,lemmaName) := kind.pairRule? | return ""
  let count := s!"

theorem Audit.countOnes (xs : List Int) :
    ({kind.voidUpdate} xs).count 1 = {Query.CountWhere.pairCountObjective op} :=
  PairCoverage.{lemmaName} xs"
  if samples.isEmpty then return count
  let codes := (gaps samples).map fun
    | .lt => ".lt"
    | .eq => ".eq"
    | .gt => ".gt"
  let inputs := (toJson (samples.map Sample.xs)).compress
  return count ++ s!"

theorem Audit.comparisons :
    PairCoverage.missing {inputs} = [{String.intercalate ", " codes}] := by decide"

/-- Render a query-independent mutable statement. -/
private def statement (kind : Transform) (samples : List Sample) (slots : Nat) (args : String) : String :=
  let header := "import Imported
import Theseus.Framework.MutableInfer

namespace App
open Theseus Framework Framework.Buffer Framework.Buffer.Mutable Logic

"
  let body := if !kind.isKeyed then
    let update := kind.voidUpdate
    let witness := if kind == .sort012 then "simp [allowed, Mutable.Elements]" else "unfold allowed; decide"
    s!"def allowed (xs : List Int) : Prop := {kind.domain}

def Claim (p : Program) : Prop :=
  Buffer.Contract p symbol allowed (fun _ => {slots}) {update}

theorem nonempty : allowed [1] := by {witness}"
  else
    s!"def allowed (xs : List Int) (_ : Int) : Prop := {kind.domain}

def layout : Scalar.Layout Int :=
  Scalar.layoutOf (cpp_select% (definition program symbol)) fun a n x => [{args}]

def objective : Mutable.Post := fun {kind.inputName} k a v =>
  {kind.post}

def Claim (p : Program) : Prop :=
  Mutable.Contract p symbol layout allowed {slots}
    (fun xs k a v => outside {kind.frame} xs k a ∧ objective xs k a v)

theorem nonempty : allowed [1] 2 := by unfold allowed; decide"
  let bridge := match kind with
    | .sort012 => "import Theseus.Framework.MutableBridge\n"
    | .mapped _ => if kind.pairRule?.isSome then "import Theseus.Framework.PairCoverage\n"
      else "import Theseus.Framework.TransformMap\n"
    | .update _ => "import Theseus.Framework.TransformUpdate\n"
    | _ => ""
  let lemmas := String.join (samples.zipIdx.map fun (s,i) => kind.sampleText s i)
  let checks := if kind.returnsBoundary && !samples.isEmpty then "import Theseus.Framework.TransformExamples\n" else ""
  bridge ++ checks ++ header ++ body ++ lemmas ++ kind.pairLemmas samples ++ "\n\nend App\n"

private def proof (kind : Transform) (symbol : String) : String :=
  let key := if !kind.isKeyed then "_" else "k"
  let (engine,command) := match kind with
    | .mapped _ => ("Discover", "cpp_discover")
    | _ => ("RegionDiscover", "cpp_discover_regions")
  let input := kind.inputName
  let conclude := match kind with
    | .mapped op => s!"Mutable.Contract.mapped {mapId op} Inferred.correct (fun _ _ => rfl)"
    | .reverse => "Mutable.Contract.determined Inferred.correct (fun _ _ => rfl)"
    | .sort012 => "Mutable.Contract.ordered Inferred.correct (fun _ _ => rfl)"
    | .keyed _ _ | .update _ => "Inferred.correct"
  s!"import Spec
import Theseus.Framework.{engine}
import Theseus.Framework.MutableBridge

namespace App
open Theseus Framework Framework.Buffer Framework.Buffer.Mutable Logic

namespace Inferred
{command} program {reprStr symbol}
  requires (fun xs _ => {kind.domain})
  modifies {kind.frame}
  ensures (fun {input} {key} a v => {kind.post})
end Inferred

theorem result : Claim program :=
  {conclude}

end App
"

/-- Shared by project discovery and generation. The signature only narrows
    the possible contracts, it says nothing about which one is intended. -/
def signatureError? (kind : Transform) (decl : Json) : Option String :=
  let types := (rows decl "parameters").toList.map fun p => str p "type"
  let ordinary := (field decl "receiver").isNull
  if !kind.isKeyed then
    if ordinary && str decl "result" == "void" && types == ["int *", "int"] then none
    else some s!"{kind.name} requires a void function taking int* and int length in that order."
  else
    let result := if kind.returnsBoundary then "int" else "void"
    if ordinary && str decl "result" == result && types.count "int" == 2 &&
        types.filter (· != "int") == ["int *"] then none
    else some s!"{kind.name} requires a {result} return, one int* and two int parameters."

def discoverLayout (fn : Func) : IO (Mutable.Flow.Plan × List String) := do
  let plan ← match Mutable.Flow.discover fn with
    | .ok plan => pure plan
    | .error why => reject "unsupported" s!"Cannot infer an in-place loop layout. {why}"
  let roles := plan.params.map fun id =>
    if id == plan.ptr then "data" else if id == plan.len then "length" else "key"
  return (plan,roles)

def prepare (kind : Transform) (samples : List Sample) (decl : Json) (fn : Func) : IO Query.Template := do
  unless samples.all kind.accepts do reject "inconsistent" "Transformation contradicts a supplied example"
  if let some why := kind.signatureError? decl then reject "unsupported" why
  let (plan,roles) ← discoverLayout fn
  let args := LoopSyntax.layoutArgs plan.params plan.ptr plan.len
  let report := obj (kind.metadata ++ kind.exampleMetadata samples ++ [("name", js kind.name), ("family", js "transform"), ("profile", js "library"),
    ("roles", toJson roles), ("slots", toJson plan.slots), ("parameters", field decl "parameters"),
    ("examples", toJson samples.length), ("domain", js kind.domain), ("objective", js kind.description)])
  let warning := if !samples.isEmpty && kind.unchangedAllowed samples then
      [s!"These examples allow the original buffer with the stated return. Review effectExample from spec --transform {kind.name} --json."]
    else []
  let missing := if !samples.isEmpty && kind.pairRule?.isSome then gaps samples else []
  let coverage := if missing.isEmpty then [] else
    [s!"Untested adjacent comparisons ({String.intercalate ", " (missing.map comparisonName)}). Review effectExample from spec --transform {kind.name} --json."]
  return ⟨kind.statement samples plan.slots args, kind.proof (str decl "key"), report, warning ++ coverage ++ [
    s!"Review {kind.name} for ({String.intercalate ", " roles}) with {plan.slots} private slots.",
    kind.description,
    "Require an allocated slice even at length zero.",
    if kind.frame == "allCells" then "The function may write anywhere within it."
    else s!"On return, preserve cells outside {kind.frame}. The claim concerns final values.",
    "Review Spec.lean and run lock and verify. This library proof does not support trust or query replay."]⟩

end Transform
end Theseus.Terminal
