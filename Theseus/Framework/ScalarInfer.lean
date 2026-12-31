import Theseus.Framework.ScalarFlow
import Theseus.Framework.ScalarLaws
import Theseus.Framework.ScalarSearch
import Theseus.Framework.ScalarStops
import Theseus.Framework.ScalarSuffix
import Theseus.Framework.ScalarRunLength
import Theseus.Framework.ScalarExtrema
import Theseus.Framework.ScalarSubarray
import Theseus.Framework.ScalarExcursion
import Theseus.Framework.ScalarWindowSearch
import Theseus.Framework.ScalarDistance
import Theseus.Framework.ScalarFor

/-! Infer read-only loop annotations from an imported definition and an
    extensional result. All data from the analysis are proposals. The
    checked proof uses the original selected body, never a replacement. -/
namespace Theseus.Framework.Buffer.Scalar.Flow

open Lean Meta Elab Command ConfigEval.EvalExpr

open LoopSyntax

private def readPath (e : Lean.Expr) : MetaM Path := do
  let a ← fields e ``Path.mk 3
  return ⟨← readTests a[0]!, ← readStore a[1]!, ← readTests a[2]!⟩

private def readPlan (e : Lean.Expr) : MetaM Plan := do
  let a ← fields e ``Plan.mk 10
  return ⟨← evalStringExpr a[0]!, ← evalStringExpr a[1]!, ← evalStringExpr a[2]!,
    ← evalListExpr evalStringExpr a[3]!, ← readStore a[4]!, ← evalStringExpr a[5]!,
    ← evalStringExpr a[6]!, ← evalStringExpr a[7]!, ← evalListExpr readPath a[8]!,
    ← evalNatExpr a[9]!⟩

private def readScan (e : Lean.Expr) : MetaM Scan := do
  let a ← whnf e
  if a.isAppOfArity ``Scan.continues 1 then return .continues (← readVal a.appArg!)
  if a.isAppOfArity ``Scan.breaks 1 then return .breaks (← readVal a.appArg!)
  if a.isAppOfArity ``Scan.windowFirst 3 then
    let args := a.getAppArgs
    return .windowFirst (← readVal args[0]!) (← readVal args[1]!) (← evalStringExpr args[2]!)
  if a.isAppOfArity ``Scan.crossing 2 then
    return .crossing (← readVal a.appFn!.appArg!) (← evalStringExpr a.appArg!)
  let fields ← fields e ``Scan.returns 2
  return .returns (← readVal fields[0]!) (← evalBoolExpr fields[1]!)

private def analyze (d : Ident) : CommandElabM (Plan × Option Scan × Bool) := do
  analyzePlanTerm "scalar" "scalar" (← `(inferWithCondition (Definition.fn $d)))
    (pair readPlan (pair (evalOptionExpr readScan) evalBoolExpr))

macro "cpp_scalar_for " ann:term:arg start:term:arg : tactic =>
  `(tactic| (
    apply Run.forLoop $ann $start
    all_goals try rfl))

macro "cpp_scalar_break " ann:term:arg start:term:arg : tactic =>
  `(tactic| (
    apply Run.breakScan $ann $start
    all_goals try rfl))

macro "scalar_sweep" : tactic =>
  `(tactic| repeat' first
    | apply Reads.negInt
    | apply Reads.negate
    | apply Reads.both
    | apply Reads.either
    | apply halfDiff
    | apply (less (t := .bool))
    | apply (equal (t := .bool))
    | apply (different (t := .bool))
    | apply (greater (t := .bool))
    | apply (atMost (t := .bool))
    | apply (atLeast (t := .bool))
    -- Match the direct arithmetic rules before a failed multiplication
    -- unifies by unfolding integerOp on compound rolling sums.
    | (with_reducible apply add)
    | (with_reducible apply sub)
    | apply mulFits
    | ((first | apply Run.postIncrease | apply Run.addAssign | apply Run.subAssign | apply Run.mulAssign)
       case hit => cpp_range_hit
       case ty => rfl
       case old => rfl
       case result => rfl)
    | cpp_scalar_step)

macro "scalar_split " cond:term:arg : tactic =>
  `(tactic| (
    apply Run.branch $cond
    case' guard => scalar_sweep
    case' positive => intro; scalar_sweep
    case' negative => intro; scalar_sweep))

macro "scalar_arith " why:str : tactic =>
  `(tactic| first | omega | fail $why)

/-- A running suffix can be reset before adding the new element or
    clamped at zero after the addition. Only the latter changes the
    quantity stored at the loop boundary. -/
private structure SuffixSum where
  id : String
  pick : String
  clamped : Bool
  deriving Inhabited

private structure Excursion where
  id : String
  rise : Bool
  deriving Inhabited

private def Excursion.pick (e : Excursion) := if e.rise then "min" else "max"

private structure Window where
  total : String
  /-- When the function returns an index, the best sum is a separate local. -/
  best : Option String
  deriving Inhabited

/-- Only the local slots representing independent coordinates survive in
    the induction state. The returned accumulator can be described by
    applying the postcondition to the consumed elements. A returned guard
    endpoint instead constrains the result between the guard operands. -/
private structure Candidate where
  flow : Plan
  coordinates : List String
  fold : Bool
  scan : Option Scan
  isFor : Bool
  streak : Option String
  previous : Option String
  balance : Option String
  subarray : Option SuffixSum
  excursion : Option Excursion
  window : Option Window
  deriving Inhabited

private def Candidate.twoEnds (c : Candidate) : Bool :=
  c.fold && c.flow.hi != c.flow.len &&
    c.flow.paths.any fun q => q.values.lookup c.flow.hi != some (.var c.flow.hi)

/-- A returned accumulator initialized from the scalar argument can
    carry a signed fold. Only the induction index is a natural. -/
private def Candidate.seeded (c : Candidate) : Bool :=
  c.fold && c.flow.hi == c.flow.len && c.streak.isNone && c.coordinates == [c.flow.lo] &&
    c.flow.locals.lookup c.flow.result == some (.var c.flow.arg)

/-- An unseeded extremum takes the first element as its initial
    accumulator. Its nonempty domain must justify that first read. -/
private def Candidate.headFold (c : Candidate) : Bool :=
  let p := c.flow
  c.fold && p.hi == p.len && c.streak.isNone && c.coordinates == [p.lo] &&
    p.locals.lookup p.lo == some (.lit 1) &&
    p.locals.lookup p.result == some (.op "[]" (.var p.ptr) (.lit 0))

/-- A zero-initialized total updated by adding the current element.
    Whether that addition is required is proved on each branch. -/
private def Candidate.sumWhere (c : Candidate) : Bool :=
  let p := c.flow
  let x := Val.op "[]" (.var p.ptr) (.var p.lo)
  let acc := Val.var p.result
  c.fold && p.hi == p.len && c.streak.isNone && c.coordinates == [p.lo] &&
    p.locals.lookup p.result == some (.lit 0) && p.paths.any fun q =>
      let v := q.values.lookup p.result
      v == some (.op "+" acc x) || v == some (.op "+" x acc)

/-- A last-match index starts at −1 and records the current cursor
    on a hit. The prefix proof checks which paths must overwrite it. -/
private def Candidate.lastIndex (c : Candidate) : Bool :=
  let p := c.flow
  c.fold && p.hi == p.len && c.streak.isNone && c.coordinates == [p.lo] &&
    p.locals.lookup p.result == some (.lit (-1)) && p.paths.any fun q =>
      q.values.lookup p.result == some (.var p.lo)

/-- A comparison-first absolute difference is an increment on either
    side of the reference. The proof checks the sign on every path. -/
private def addsDistance (p : Plan) (ref : String) : Bool :=
  let x := Val.op "[]" (.var p.ptr) (.var p.lo)
  let adds := fun a b => some (Val.op "+" (.var p.result) (.op "-" a b))
  p.paths.any fun q =>
    let result := q.values.lookup p.result
    result == adds x (.var ref) || result == adds (.var ref) x

private def Candidate.distance (c : Candidate) : Bool :=
  let p := c.flow
  c.fold && p.hi == p.len && !p.arg.isEmpty && c.coordinates == [p.lo] &&
    p.locals.lookup p.result == some (.lit 0) && addsDistance p (c.previous.getD p.arg)

private def Candidate.signed (c : Candidate) : Bool :=
  match c.scan with
  | some (.crossing ..) | some (.windowFirst ..) => true
  | some (.returns _ signedFallback) => signedFallback
  | _ => c.distance || c.window.isSome || c.subarray.isSome || c.excursion.isSome || c.seeded || c.headFold || c.sumWhere || c.lastIndex

/-- A flag starts at zero or one and can only keep its value or
    switch to the other constant. Check the requested prefix law on
    each path, including the path that leaves the flag alone. -/
private def Candidate.flag (c : Candidate) : Bool := Id.run do
  let p := c.flow
  unless c.fold && p.hi == p.len && c.coordinates == [p.lo] do return false
  let some (.lit init) := p.locals.lookup p.result | return false
  unless init == 0 || init == 1 do return false
  let changed := some (Val.lit (1 - init))
  let writes := p.paths.map (·.values.lookup p.result)
  return writes.contains changed && writes.all fun x => x == changed || x == some (.var p.result)

/-- A reset or a saved endpoint suggests a suffix statistic. Each path
    still has to implement the requested recurrence. -/
private def Candidate.suffix (c : Candidate) : Bool :=
  c.fold && !c.twoEnds && c.flow.paths.any fun q =>
    let v := q.values.lookup c.flow.result
    v == some (.lit 0) || v == some (.op "+" (.var c.flow.lo) (.lit 1))

/-- If the result records an incremented local, try eliminating that
    local too. The step proof checks both updates on every path. -/
private def streak? (p : Plan) (fields : List String) : Option String := do
  guard (p.hi == p.len)
  let [id] := fields.erase p.lo | none
  let next := some (Val.op "+" (.var id) (.lit 1))
  guard (p.paths.any fun q => q.values.lookup id == next && q.values.lookup p.result == next)
  return id

/-- A transition count or total variation starts with the caller's
    previous value. Propose the last consumed element for this local,
    then check the assignment on every path. -/
private def previous? (p : Plan) (fields : List String) : Option String := do
  guard (p.hi == p.len && p.locals.lookup p.result == some (.lit 0))
  let [id] := fields.erase p.lo | none
  guard (p.locals.lookup id == some (.var p.arg))
  let current := some (Val.op "[]" (.var p.ptr) (.var p.lo))
  guard (p.paths.any fun q => q.values.lookup id == current)
  let next := some (Val.op "+" (.var p.result) (.lit 1))
  guard (addsDistance p id || p.paths.any fun q => q.values.lookup p.result == next)
  return id

/-- Two locals start at the seed. The auxiliary one accumulates each
    adjustment. The returned one may retain a previous balance. -/
private def balance? (p : Plan) (fields : List String) : Option String := do
  guard (p.hi == p.len && p.locals.lookup p.result == some (.var p.arg))
  let [id] := fields.erase p.lo | none
  guard (p.locals.lookup id == some (.var p.arg))
  let current := Val.op "[]" (.var p.ptr) (.var p.lo)
  let next := some (Val.op "+" (.var id) current)
  guard (p.paths.all fun q => q.values.lookup id == next)
  return id

/-- Two accumulators start together at zero or the first element.
    A comparison with a constant suggests the direction and whether
    the addition precedes the reset. The proof checks the threshold. -/
private def subarray? (p : Plan) (fields : List String) : Option SuffixSum := do
  guard (p.hi == p.len)
  let [id] := fields.erase p.lo | none
  let some seed := p.locals.lookup id | none
  guard (p.locals.lookup p.result == some seed)
  guard ((seed == .lit 0 && p.locals.lookup p.lo == some (.lit 0)) ||
    (seed == .op "[]" (.var p.ptr) (.lit 0) && p.locals.lookup p.lo == some (.lit 1)))
  let x := Val.op "[]" (.var p.ptr) (.var p.lo)
  let added := Val.op "+" (.var id) x
  guard (p.paths.any fun q => q.values.lookup id == some added)
  let q ← p.paths.find? fun q => (q.values.lookup id).any fun v =>
    v == .op "+" (.lit 0) x || v == x || v == .lit 0
  let some (.op op a b, yes) := q.resolved.find? (fun
    | (.op op v (.lit _), _) | (.op op (.lit _) v, _) =>
      ["<", "<=", ">", ">="].contains op && (v == added || v == .var id)
    | _ => false) | none
  let clamped := a == added || b == added
  guard (!clamped || seed == .lit 0)
  let negative := (a == added || a == .var id) == (op == "<" || op == "<=")
  return ⟨id, if negative == yes then "max" else "min", clamped⟩

/-- The operand order suggests whether to remember the lowest or the
    highest earlier reading. Every executed subtraction must fit. -/
private def excursion? (p : Plan) (fields : List String) : Option Excursion := do
  guard (p.hi == p.len && p.locals.lookup p.result == some (.lit 0))
  let [id] := fields.erase p.lo | none
  guard (p.locals.lookup id == some (.var p.arg))
  let x := Val.op "[]" (.var p.ptr) (.var p.lo)
  guard (p.paths.any fun q => q.values.lookup id == some x)
  if p.paths.any (fun q => q.values.lookup p.result == some (.op "-" x (.var id))) then
    return ⟨id, true⟩
  guard (p.paths.any fun q => q.values.lookup p.result == some (.op "-" (.var id) x))
  return ⟨id, false⟩

/-- A fill path adds the current item. A slide first removes the item
    at distance key. The split, first winner and subsequent comparisons
    still have to establish the requested objective on every path. -/
private def window? (p : Plan) (fields : List String) : OptionT (Except String) Window := do
  guard (p.hi == p.len && !p.arg.isEmpty && p.locals.lookup p.lo == some (.lit 0))
  let input := Val.op "[]" (.var p.ptr) (.var p.lo)
  let aux := fields.erase p.lo
  let some id := aux.find? (fun id => p.paths.any fun q =>
    q.values.lookup id == some (.op "+" (.var id) input)) | failure
  guard (p.locals.lookup id == some (.lit 0))
  let best ← match aux.erase id with
    | [] => do
      guard (p.locals.lookup p.result == some (.lit 0))
      pure none
    | [best] => do
      guard (p.locals.lookup p.result == some (.lit (-1)) && p.locals.lookup best == some (.lit 0))
      guard (p.paths.any fun q => q.values.lookup best == q.values.lookup id)
      pure (some best)
    | _ => failure
  let old := Val.op "[]" (.var p.ptr) (.op "-" (.var p.lo) (.var p.arg))
  let added := Val.op "+" (.var id) input
  if p.paths.any (fun q => q.values.lookup id == some (.op "-" added old)) then
    throwThe String "window addition precedes removal. The intermediate sum can overflow even when both windows fit. Check the arithmetic order."
  guard (p.paths.any fun q => q.values.lookup id ==
    some (.op "+" (.op "-" (.var id) old) input))
  return ⟨id, best⟩

private def propose (input : Plan × Option Scan × Bool) : Except String Candidate := do
  let (p, scan, isFor) := input
  let ids := p.locals.map Prod.fst
  unless ids.contains p.lo && ids.contains p.result do
    throw "need local induction variable and returned local"
  if scan.isSome && p.result != p.lo then throw "a short-circuit scan must return the lower bound"
  let fold := p.result != p.lo && p.result != p.hi
  let fields := if fold then ids.erase p.result else ids
  let streak := if fold then streak? p fields else none
  let previous := if fold && streak.isNone then previous? p fields else none
  let balance := if fold && streak.isNone && previous.isNone then balance? p fields else none
  let subarray := if fold then subarray? p fields else none
  let excursion := if fold && previous.isNone then excursion? p fields else none
  let window ← match scan with
    | some (.windowFirst _ _ total) => do
      let some slide ← (window? p fields).run | throw "expected a fill and a remove-before-add slide"
      unless slide.total == total do throw "expected a rolling sum before the return test"
      pure (some slide)
    | _ => if fold then (window? p fields).run else pure none
  let sum := match scan with | some (.crossing _ id) => some id | _ => none
  let coords := fields.filter fun id =>
    ![sum, streak, previous, balance, window.map Window.total, window.bind Window.best,
      subarray.map SuffixSum.id, excursion.map Excursion.id].contains (some id)
  return ⟨p, coords, fold, scan, isFor, streak, previous, balance, subarray, excursion, window⟩

private def tuple (xs : List String) := "(" ++ String.intercalate ", " xs ++ ")"

private def coord (c : Candidate) (id : String) : Except String String := do
  let i := c.coordinates.idxOf id
  unless i < c.coordinates.length do throw s!"no induction coordinate for {id}"
  return "w" ++ String.join (List.replicate i ".2") ++
    (if i+1 == c.coordinates.length then "" else ".1")

private def accesses : Val → List Val
  | .op "[]" _ i => [i]
  | .op _ a b => accesses a ++ accesses b
  | _ => []

private def Candidate.readsPrevious (c : Candidate) : Bool :=
  let prev := Val.op "-" (.var c.flow.lo) (.lit 1)
  c.flow.paths.any fun path => path.resolved.any fun (test, _) => (accesses test).contains prev

private def Candidate.pairRun (c : Candidate) : Bool :=
  c.streak.isSome && c.readsPrevious

/-- Recover the hit predicate from the objective on one element or, when
    comparing neighbors, on two. The source only suggests the arity. -/
private def currentRun (c : Candidate) (xs i : String) : String :=
  if c.pairRun then
    "(currentPairRun (" ++ xs ++ ".take " ++ i ++ ") (fun pair => objective [pair.1, pair.2] key == 2))"
  else "((" ++ xs ++ ".take " ++ i ++ ").reverse.findIdx (fun x => !(objective [x] key == 1)))"

/-- An update on every path suggests the last reading. If a path keeps
    the old value, try the running extremum supplied by the contract.
    Both the comparison and the two assignments still need proofs. -/
private def Candidate.record (c : Candidate) : Bool := Id.run do
  let some id := c.previous | return false
  return !c.distance && c.flow.paths.any fun q => q.values.lookup id == some (.var id)

private def runningTotal (c : Candidate) (xs i : String) : String := Id.run do
  if c.window.isSome then return "(rollingSum " ++ xs ++ " key.toNat " ++ i ++ ")"
  let fold := "((" ++ xs ++ ".take " ++ i ++ ").foldl "
  if let some e := c.excursion then return fold ++ e.pick ++ " key)"
  let some s := c.subarray | return fold ++ "(· + ·) key)"
  let raw := fold ++ "(fun a x => " ++ s.pick ++ " 0 a + x) 0)"
  return if s.clamped then "(" ++ s.pick ++ " 0 " ++ raw ++ ")" else raw

private def Candidate.running (c : Candidate) (id : String) : Bool :=
  c.window.map Window.total == some id || c.balance == some id || c.subarray.map SuffixSum.id == some id || c.excursion.map Excursion.id == some id

private def Candidate.windowBest? (c : Candidate) := c.window.bind Window.best

private def bestSum (xs i : String) := "(windowBest (" ++ xs ++ ".take " ++ i ++ ") key.toNat windowPick)"

private def previousValue (c : Candidate) (xs i : String) : String :=
  "((" ++ xs ++ ".take " ++ i ++ (if c.record then ").foldl recordBest key)" else ").getLastD key)")

/-- A position selected from the consumed prefix is itself used as a
    read index. The branch and the assignment are still checked against
    the comparison given by the statement's argObjective lemma. -/
private def Candidate.argIndex (c : Candidate) : Bool :=
  let p := c.flow
  c.fold && p.hi == p.len && c.coordinates == [p.lo] && c.streak.isNone && c.previous.isNone &&
    p.locals.lookup p.lo == some (.lit 1) && p.locals.lookup p.result == some (.lit 0) &&
    p.paths.any fun path => path.resolved.any fun (test, _) =>
      (accesses test).contains (.var p.result)

private def number (c : Candidate) (xs : String) : Val → Except String String
  | .var id => do
    if id == c.flow.len then return xs ++ ".length"
    if c.window.isSome && id == c.flow.arg then return "key.toNat"
    if id == c.flow.result && c.argIndex then
      return "(objective (" ++ xs ++ ".take " ++ (← coord c c.flow.lo) ++ ") key)"
    if let some streak := c.streak then
      let i ← coord c c.flow.lo
      if id == streak then return currentRun c xs i
      if id == c.flow.result then return "(objective (" ++ xs ++ ".take " ++ i ++ ") key)"
    coord c id
  | .lit n => if n < 0 then throw "negative induction coordinate" else pure (toString n)
  | .read .. => throw "expected a scalar induction coordinate"
  | .op op x y => do
    unless ["+", "-", "/", "*", "%"].contains op do throw s!"unsupported induction operation {op}"
    return "(" ++ (← number c xs x) ++ " " ++ op ++ " " ++ (← number c xs y) ++ ")"

private def values (c : Candidate) (store : List (String × Val)) : Except String String := do
  return tuple (← c.coordinates.mapM fun id => do
    let some v := store.lookup id | throw s!"missing post-state for {id}"
    number c "c.xs" v)

/-- An unseeded pair count begins with the second reading. The empty
    input leaves the cursor one past the supplied length. -/
private def Candidate.pairCount (c : Candidate) : Bool :=
  let p := c.flow
  c.fold && p.hi == p.len && c.coordinates == [p.lo] && c.previous.isNone && c.streak.isNone &&
    p.locals.lookup p.lo == some (.lit 1) && p.locals.lookup p.result == some (.lit 0) &&
    c.readsPrevious

private def annotation (c : Candidate) : Except String String := do
  let p := c.flow
  let l ← coord c p.lo
  let r ← number c "xs" (.var p.hi)
  let base := if c.pairCount || c.argIndex then "1 ≤ w ∧ w ≤ max 1 xs.length"
    else if c.headFold then "1 ≤ w ∧ w ≤ xs.length"
    else if c.fold then l ++ " ≤ " ++ r
    else l ++ " ≤ objective xs key ∧ objective xs key ≤ " ++ r
  let valid := if p.hi == p.len then base else base ++ " ∧ " ++ r ++ " ≤ xs.length"
  let ty := String.intercalate " × " (c.coordinates.map fun _ => "Nat")
  let ints := p.locals.map Prod.fst -- local bindings precede the parameters
  let order := ints.reverse ++ (p.params.erase p.ptr).reverse
  let update := match c.scan with
    | some (.crossing _ total) => some (total,"(xs.take j).foldl (· + ·) 0")
    | some (.windowFirst _ _ total) => some (total,"rollingSum xs key.toNat j")
    | _ => none
  if let some (total,term) := update then
    let slots := order.map fun id =>
      if id == total then term
      else if id == p.arg then "key" else if id == p.len then "xs.length" else "w"
    return "def inferred (xs : List Int) (key : Int) (after : Bool) (w : Nat) : List Int :=\n" ++
      "  let j := if after then w+1 else w\n  [" ++ String.intercalate ", " slots ++ "]"
  let slots ← order.mapM fun id => do
    if id == p.arg then return "key"
    if c.previous == some id then return previousValue c "xs" l
    if c.running id then return runningTotal c "xs" l
    if c.windowBest? == some id then return bestSum "xs" l
    if c.fold && id == p.result then
      let tail := if c.twoEnds then " ++ xs.drop " ++ r else ""
      return "objective (xs.take " ++ l ++ tail ++ ") key"
    number c "xs" (.var id)
  if let some (.returns ..) := c.scan then
    let binder := if p.arg.isEmpty then "_" else "key"
    return s!"def inferred (xs : List Int) ({binder} : Int) (w : Nat) : List Int := [" ++
      String.intercalate ", " slots ++ "]"
  return String.intercalate "\n" [
    "def inferred (xs : List Int) (key : Int) : Loop (" ++ ty ++ ") where",
    "  valid w := " ++ valid,
    "  slots _ := " ++ toString p.slots,
    "  locals w := [" ++ String.intercalate ", " slots ++ "]",
    "  rank w := " ++ (if c.scan.isSome then "objective xs key" else r) ++ " - " ++ l]

private def value (c : Candidate) : Val → Except String String
  | .lit n => return (if n < 0 then "(" else "(↑") ++ toString n ++ " : Int)"
  | .op "[]" _ i => return "c.xs[" ++ (← number c "c.xs" i) ++ "]"
  | .op "-" a b => do
    if c.distance || c.excursion.isSome || c.window.isSome then return "(" ++ (← value c a) ++ " - " ++ (← value c b) ++ ")"
    return "(↑" ++ (← number c "c.xs" (.op "-" a b)) ++ " : Int)"
  | .op "+" (.op "-" a b) x => do
    unless c.window.isSome do throw "expected a sliding window update"
    return "(" ++ (← value c (.op "-" a b)) ++ " + " ++ (← value c x) ++ ")"
  | .op "+" (.lit 0) (.op "[]" _ i) => do
    unless c.subarray.isSome do throw "expected a restarted sum"
    return "(0 + c.xs[" ++ (← number c "c.xs" i) ++ "])"
  | .op "+" (.var id) (.op "[]" _ i) => do
    unless c.running id do throw "expected a running sum of adjustments"
    let current := runningTotal c "c.xs" (← coord c c.flow.lo)
    return "(" ++ current ++ " + c.xs[" ++ (← number c "c.xs" i) ++ "])"
  | .var id => do
    if id == c.flow.arg then return "key"
    if c.running id then return runningTotal c "c.xs" (← coord c c.flow.lo)
    if c.windowBest? == some id then return bestSum "c.xs" (← coord c c.flow.lo)
    if c.previous == some id then return previousValue c "c.xs" (← coord c c.flow.lo)
    if c.signed && id == c.flow.result then
      return "(objective (c.xs.take " ++ (← coord c c.flow.lo) ++ ") key)"
    return "(↑" ++ (← number c "c.xs" (.var id)) ++ " : Int)"
  | x => return "(↑" ++ (← number c "c.xs" x) ++ " : Int)"

private def conditionText (c : Candidate) : Val → Except String String
  | .op "!" a _ => return "(¬ " ++ (← conditionText c a) ++ ")"
  | .op "&&" a b => return "(" ++ (← conditionText c a) ++ " ∧ " ++ (← conditionText c b) ++ ")"
  | .op "||" a b => return "(" ++ (← conditionText c a) ++ " ∨ " ++ (← conditionText c b) ++ ")"
  | test => predicate (value c) test

private def closeStep (c : Candidate) (q : Path) : Except String (List String) := do
  let next ← values c q.values
  let step := "refine ⟨" ++ next ++ ", by (try dsimp); first | omega | (unfold objective at *; omega) | fail \"invariant preservation\", " ++
    "by (try dsimp); first | omega | (unfold objective at *; omega) | fail \"strict decrease\", ?_, rfl⟩"
  if !c.fold then return [step, "rfl"]
  if c.distance then
    let carry := if c.previous.isSome then ", previousStep _ _ inRange" else ""
    return [step, "rw [advance" ++ carry ++ "]", "rfl"]
  if c.sumWhere then return [step, "rw [advance]", "rfl"]
  if c.record then
    return [step, "simp only [recordObjective, recordBest] at *",
      "rw [recordStep _ _ _ _ inRange, foldStep _ _ _ inRange]",
      "simp only [decide_eq_true_eq]",
      "split <;> first",
      "  | (exfalso; omega)",
      "  | (rw [Int.max_eq_left (by omega)]; rfl)",
      "  | (rw [Int.max_eq_right (by omega)]; rfl)",
      "  | (rw [Int.min_eq_left (by omega)]; rfl)",
      "  | (rw [Int.min_eq_right (by omega)]; rfl)",
      "  | fail \"running record or count disagrees with the path\""]
  if let some id := c.windowBest? then
    let some best := q.values.lookup id | throw "missing best window sum"
    let some start := q.values.lookup c.flow.result | throw "missing winning window index"
    return [step,
      "have saved : windowBest (c.xs.take (w+1)) key.toNat windowPick = " ++ (← value c best) ++ " := by",
      "  rw [windowPrefixStep _ _ _ (by intro x; simp [windowPick, windowMaximum]) inRange, slide]",
      "  simp only [windowPick, windowMaximum, ↓reduceIte, Bool.false_eq_true] at *",
      "  split",
      "  · have short : (c.xs.take w).length < key.toNat := by simp only [List.length_take]; omega",
      "    first | (rw [windowShort _ _ _ short] <;> omega) | omega",
      "  · split <;> scalar_arith \"best window sum disagrees with the path\"",
      "have winner : objective (c.xs.take (w+1)) key = " ++ (← value c start) ++ " := by",
      "  simp only [windowObjective]",
      "  rw [windowIndexPrefixStep _ _ _ _ inRange, slide]",
      "  simp only [windowPick, windowBetter, windowMaximum, windowLast, decide_eq_true_eq, ↓reduceIte, Bool.false_eq_true] at *",
      "  split",
      "  · have short : (c.xs.take w).length < key.toNat := by simp only [List.length_take]; omega",
      "    first | (rw [windowIndexShort _ _ _ _ short] <;> omega) | omega",
      "  · split",
      "    · scalar_arith \"first full window must start at zero\"",
      "    · split <;> scalar_arith \"winning window index or tie policy disagrees with the path\"",
      "rw [winner, saved, slide]", "rfl"]
  if c.window.isSome then
    return [step,
      "simp only [objective, windowBest_eq] at *",
      "rw [windowPrefixStep _ _ _ (by intro x; omega) inRange, slide]",
      "split <;> first",
      "  | (exfalso; omega)",
      "  | (rw [windowShort _ _ _ (by simp only [List.length_take]; omega)]; rfl)",
      "  | (split <;> first",
      "      | (exfalso; omega) | rfl",
      "      | (rw [Int.max_eq_left (by omega)]; rfl)",
      "      | (rw [Int.max_eq_right (by omega)]; rfl)",
      "      | (rw [Int.min_eq_left (by omega)]; rfl)",
      "      | (rw [Int.min_eq_right (by omega)]; rfl)",
      "      | fail \"window update disagrees with the path\")"]
  if let some e := c.excursion then
    let some anchor := q.values.lookup e.id | throw "missing earlier reading"
    let some best := q.values.lookup c.flow.result | throw "missing best change"
    let prior := e.pick ++ " " ++ runningTotal c "c.xs" "w" ++ " c.xs[w]"
    let gap := if e.rise then "c.xs[w] - " ++ prior else prior ++ " - c.xs[w]"
    return [step,
      "have nonneg : 0 ≤ objective (c.xs.take w) key := excursionNonneg _",
      "have saved : max (objective (c.xs.take w) key) (" ++ gap ++ ") = " ++ (← value c best) ++
        " := by scalar_arith \"ordered difference disagrees with the path\"",
      "have earlier : " ++ prior ++ " = " ++ (← value c anchor) ++
        " := by scalar_arith \"prior extremum disagrees with the path\"",
      "unfold objective at *",
      "rw [excursionStep _ _ _ _ inRange, foldStep _ _ _ inRange, saved, earlier]", "rfl"]
  if let some s := c.subarray then
    let current := runningTotal c "c.xs" "w"
    let base := if s.clamped then current else s.pick ++ " 0 " ++ current
    let raw := "(" ++ base ++ " + c.xs[w])"
    let updated := if s.clamped then s.pick ++ " 0 " ++ raw else raw
    let some localSum := q.values.lookup s.id | throw "missing suffix"
    let some best := q.values.lookup c.flow.result | throw "missing optimum"
    -- Add the sign fact only at the leaf. Introducing it before the
    -- split can close an impossible arm before the script visits it.
    let sign := if !s.clamped then [] else
      let bound := if s.pick == "max" then
          "0 ≤ objective (c.xs.take w) key := (subarrayMax_spec _).2 [] [] (c.xs.take w) rfl"
        else "0 ≥ objective (c.xs.take w) key := (subarrayMin_spec _).2 [] [] (c.xs.take w) rfl"
      ["have sign : " ++ bound]
    return [step] ++ sign ++ [
      "have saved : " ++ s.pick ++ " (objective (c.xs.take w) key) " ++ raw ++
        " = " ++ (← value c best) ++ " := by scalar_arith \"subarray optimum disagrees with the path\"",
      "have suffixEq : " ++ updated ++ " = " ++ (← value c localSum) ++ " := by scalar_arith \"suffix restart disagrees with the path\"",
      "unfold objective at *",
      if c.headFold then "rw [subarrayHeadStep _ _ positive inRange, foldStep _ _ _ inRange]"
      else "rw [subarrayStep _ _ _ inRange, foldStep _ _ _ inRange]",
      "rw [saved, suffixEq]", "rfl"]
  if c.seeded || c.headFold then
    return [step, "unfold objective at *",
      if c.balance.isSome then "rw [balanceStep _ _ _ inRange, foldStep _ _ _ inRange]"
      else if c.headFold then "rw [headFoldStep _ _ positive inRange]" else "rw [foldStep _ _ _ inRange]",
      "first",
      "  | rfl",
      "  | (rw [Int.max_eq_left (by omega)]; rfl)",
      "  | (rw [Int.max_eq_right (by omega)]; rfl)",
      "  | (rw [Int.min_eq_left (by omega)]; rfl)",
      "  | (rw [Int.min_eq_right (by omega)]; rfl)",
      "  | fail \"fold update disagrees with the path\""]
  if c.streak.isSome then
    let setup := [step, "unfold objective at *", "try simp only [longestRun_eq] at *"]
    let pair := ["simp only [longestPairRun_eq, longestPairRun_pair_beq] at *"]
    if c.pairRun && q.values.lookup c.flow.result == some (.lit 1) then
      return setup ++ pair ++ ["have start : w = 0 := by omega", "subst w",
        "rw [currentPairRunStart _ _ inRange, longestPairRunStart _ _ inRange] <;> rfl"]
    let update := if c.pairRun then pair ++ ["have positive : 1 ≤ w := by omega",
      "rw [currentPairRunStep _ _ positive inRange, longestPairRunStep _ _ positive inRange]"]
    else ["simp only [longestRun_singleton_beq] at *",
      "rw [streakStep _ _ inRange, longestRunStep _ _ inRange]"]
    return setup ++ update ++ [
      "simp only [decide_eq_true_eq]",
      "split <;> first", "  | rfl", "  | (exfalso; omega)",
      "  | (rw [Nat.max_eq_left (by omega)]; rfl)",
      "  | (rw [Nat.max_eq_right (by omega)]; rfl)",
      "  | fail \"run length update disagrees with the path\""]
  if c.twoEnds then
    return [step, "simp only [objective, List.count_eq_countP]",
      "first | rw [countOutsideLeft _ _ _ inRange] | rw [countOutsideRight _ _ _ positive last, Theseus.Framework.Buffer.predIndex positive]",
      "try simp only [beq_iff_eq, decide_eq_true_eq]",
      "split <;> first | contradiction | rfl | (exfalso; omega) | fail \"endpoint count disagrees with the path\""]
  if c.argIndex then
    return [step, "simp only [argObjective] at *", "rw [argIndexStep _ _ positive inRange]",
      "simp only [decide_eq_true_eq]",
      "split <;> first | rfl | (exfalso; omega) | fail \"selected index disagrees with the ordering or tie rule\""]
  let update := if c.pairCount then
      "rw [pairCountStep _ _ positive inRange]; simp only [decide_eq_true_eq]"
    else if c.previous.isSome then
      "rw [transitionStep _ _ _ inRange, previousStep _ _ inRange]; simp only [decide_eq_true_eq]"
    else if c.flag then
      "(first | rw [anyStep _ _ inRange] | rw [allStep _ _ inRange]); simp only [decide_eq_true_eq]"
    else if c.lastIndex then
      "rw [lastIndexStep _ _ inRange]; simp only [decide_eq_true_eq]"
    else if c.suffix then
      "(first | rw [lastEndStep _ _ inRange] | rw [sinceLastStep _ _ inRange]); simp only [decide_eq_true_eq]"
    else "first | rw [countStep _ _ inRange] | (rw [countPStep _ _ inRange]; simp only [decide_eq_true_eq])"
  return [step, "unfold objective", update,
    "split <;> first | contradiction | rfl | (exfalso; omega) | fail \"prefix update disagrees with the path\""]

/-- Establish the exact next total before executing a checked addition.
    In particular, skipping a zero is allowed even if the filter accepts it. -/
private def sumStep (c : Candidate) (q : Path) : Except String (List String) := do
  let p := c.flow
  let i ← coord c p.lo
  let total := "objective (c.xs.take " ++ i ++ ") key"
  let x := "c.xs[" ++ i ++ "]"
  let rhs ← match q.values.lookup p.result with
    | some (.var id) => do
      unless id == p.result do throw "expected the previous total"
      pure total
    | some (.op "+" (.var _) _) => pure (total ++ " + " ++ x)
    | some (.op "+" _ (.var _)) => pure (x ++ " + " ++ total)
    | _ => throw "expected a conditional sum of the current element"
  let lines := [
    "have advance : objective (c.xs.take (" ++ i ++ " + 1)) key = " ++ rhs ++ " := by",
    "  unfold objective",
    "  rw [foldStep _ _ _ inRange]",
    "  split <;> first | rfl | omega | fail \"conditional sum disagrees with the path\""]
  if rhs == total then return lines
  return lines ++ ["have addFits : Fits (" ++ rhs ++ ") := by",
    "  rw [← advance]", "  exact foldPrefixFits c.xs _ 0 domain.2.2 (Nat.succ_le_of_lt inRange)"]

private def distanceUpdate (c : Candidate) (q : Path) : Except String (List String) := do
  let some next := q.values.lookup c.flow.result | throw "missing distance update"
  let rhs ← match next with
    | .op "+" a (.op "-" x y) =>
      pure ("(" ++ (← value c a) ++ " + " ++ (← value c (.op "-" x y)) ++ ")")
    | _ => value c next
  return ["have advance : objective (c.xs.take (w+1)) key = " ++ rhs ++ " := by",
    "  rw [increment]", "  scalar_arith \"distance increment disagrees with the path\"",
    "have addFits : Fits " ++ rhs ++ " := by rw [← advance]; exact nextFits"]

/-- Rebuild the branch tree from the substituted paths. Each recursive
    call consumes a comparison. Both sides must have at least one path. -/
private def discharge (c : Candidate) : Nat → List Path → Except String (List String)
  | 0, _ => throw "path depth limit"
  | fuel+1, paths => do
    if let [q] := paths then
      unless q.resolved.isEmpty do throw "uncovered path"
      let before ← if c.distance then distanceUpdate c q else if c.sumWhere then sumStep c q else pure []
      return before ++ ["scalar_sweep"] ++ (← closeStep c q)
    let (test,yes,no) ← splitPaths paths Path.resolved fun q tail => {q with resolved := tail}
    let mut lines := []
    let cond ← conditionText c test
    for (index,j) in (accesses test).eraseDups.zipIdx do
      let i ← number c "c.xs" index
      let h := "inside" ++ toString j
      lines := lines ++ ["have " ++ h ++ " : " ++ i ++ " < c.xs.length := by scalar_arith \"array index bound\"",
        "have hit" ++ toString j ++ " : c.xs[" ++ i ++ "]? = some c.xs[" ++ i ++ "] := List.getElem?_eq_getElem " ++ h]
      if !c.fold then
        if index == .var c.flow.lo then
          -- Retain the entire predicate. A sequence of branches can test
          -- its clauses separately before committing to a match.
          lines := lines ++ ["have before : " ++ i ++ " ≤ objective c.xs key := by omega",
            "unfold objective at before",
            "have cut := (firstAt _ _ _ " ++ h ++ " before).symm",
            "simp only [decide_eq_false_iff_not] at cut"]
          continue
        let cut := "have cut : " ++ i ++ " < objective c.xs key ↔ "
        let byOrder := ["    unfold objective",
          "    rw [← partitionAt _ _ ordered (by simp only [decide_eq_true_eq]; intros; omega) _ " ++ h ++ "]",
          "    simp only [decide_eq_false_iff_not] <;> omega"]
        lines := lines ++ ["have ordered : c.xs.Pairwise (· ≤ ·) := by first | assumption | exact domain.2 | exact domain.1 | fail \"monotonicity requires a sorted view\"",
          "first", "  | " ++ cut ++ cond ++ " := by"] ++ indent byOrder ++
          ["  | " ++ cut ++ "¬ " ++ cond ++ " := by"] ++ indent byOrder ++
          ["  | fail \"the result predicate must partition the observed comparison at the read index\""]
    let cursor := Val.var c.flow.lo
    let width := Val.var c.flow.arg
    let fills := test == .op "<" cursor width || test == .op ">" width cursor
    let slides := test == .op ">=" cursor width || test == .op "<=" width cursor
    if c.window.isSome && (fills || slides) then
      let fill := [
        "intro early",
        "have filling : w < key.toNat := by omega",
        "have slide := rollingFillStep _ _ filling inRange",
        "rw [slide] at nextFits"]
      let move := [
        "intro later",
        "have full : key.toNat ≤ w := by omega",
        "have outgoing := List.getElem?_eq_getElem (show w - key.toNat < c.xs.length by omega)",
        "have indexEq : (↑w : Int) - key = ↑(w - key.toNat) := by omega",
        "have removed : Fits (((c.xs.take w).drop (w+1-key.toNat)).sum) := domain.2.2.2.2 w (List.mem_range.mpr inRange) full",
        "rw [← rollingRemove _ _ positive full inRange] at removed",
        "have slide := rollingShiftStep _ _ full inRange",
        "rw [slide] at nextFits"]
      let (left, right) := if fills then (fill, move) else (move, fill)
      return lines ++ ["scalar_sweep", "apply Run.branch (" ++ cond ++ ")", "case guard => scalar_sweep",
        "case positive =>"] ++ indent (left ++ (← discharge c fuel yes)) ++ ["case negative =>"] ++
        indent (right ++ (← discharge c fuel no))
    let branch := if c.distance || c.sumWhere then
        ["apply Run.branch (" ++ cond ++ ")", "case guard => scalar_sweep", "case positive =>"]
      else ["scalar_split " ++ cond, "case positive =>"]
    let enter := if c.distance || c.sumWhere then ["intro"] else []
    return lines ++ ["scalar_sweep"] ++ branch ++
      indent (enter ++ (← discharge c fuel yes)) ++ ["case negative =>"] ++
      indent (enter ++ (← discharge c fuel no))

private def propagate (c : Candidate) : Except String (List String) := do
  let p := c.flow
  let l ← coord c p.lo
  let mut lines := ["intro w valid progress"]
  if c.fold then
    lines := lines ++ ["have inRange : " ++ l ++ " < c.xs.length := by scalar_arith \"array index bound\""]
  if c.twoEnds then
    let r ← coord c p.hi
    lines := lines ++ ["have positive : 0 < " ++ r ++ " := by omega",
      "have last : " ++ r ++ " ≤ c.xs.length := by omega",
      "have small : objective (c.xs.take " ++ l ++ " ++ c.xs.drop " ++ r ++ ") key ≤ " ++
        l ++ " + (c.xs.length - " ++ r ++ ") := by",
      "  unfold objective", "  refine Nat.le_trans (by first | apply countBound | apply countPBound) ?_",
      "  rw [List.length_append, List.length_take, List.length_drop]; omega"]
  else if c.window.isSome then
    lines := lines ++ [
      "have positive : 0 < key.toNat := by omega",
      "have inputAt := List.getElem?_eq_getElem inRange",
      "have nextFits : Fits (rollingSum c.xs key.toNat (w + 1)) := domain.2.2.2.1 _ (List.mem_range.mpr (by omega))",
      "unfold Fits at nextFits"]
  else if c.distance then
    let mode := toString c.previous.isSome
    let ref := if c.previous.isSome then "((c.xs.take w).getLastD key)" else "key"
    lines := lines ++ [
      "have inputAt := List.getElem?_eq_getElem inRange",
      "have increment : objective (c.xs.take (w+1)) key = objective (c.xs.take w) key + max (c.xs[w] - " ++
        ref ++ ") (" ++ ref ++ " - c.xs[w]) := distanceStep c.xs key " ++ mode ++ " inRange",
      "have nextFits : Fits (objective (c.xs.take (w+1)) key) := (distanceSafe_iff c.xs key " ++ mode ++
        ").2 domain.2.2 _ (List.mem_range.mpr (by omega))",
      "have both := distanceStepFits c.xs key " ++ mode ++ " domain.2.2 inRange",
      "simp only [Fits, ↓reduceIte, Bool.false_eq_true] at both"]
  else if c.excursion.isSome then
    lines := lines ++ [
      "have inputAt := List.getElem?_eq_getElem inRange",
      "have gapFits := excursionFits c.xs key _ _ domain.2.2 inRange",
      "unfold Fits at gapFits"]
  else if c.subarray.isSome then
    if c.headFold then lines := lines ++ ["have positive : 1 ≤ w := valid.1"]
    lines := lines ++ [
      "have inputAt := List.getElem?_eq_getElem inRange",
      "have nextFits := foldPrefixFits c.xs _ 0 domain.2.2 (Nat.succ_le_of_lt inRange)",
      "rw [foldStep _ _ _ inRange] at nextFits",
      "unfold Fits at nextFits"]
  else if c.headFold then
    lines := lines ++ ["have positive : 1 ≤ w := valid.1"]
  else if c.argIndex then
    lines := lines ++ [
      "have positive : 1 ≤ w := valid.1",
      "have earlier : objective (c.xs.take w) key < w := by",
      "  rw [argObjective]", "  exact argIndexInside _ _ positive inRange"]
  else if c.pairCount then
    lines := lines ++ [
      "have positive : 1 ≤ w := valid.1",
      "have small : objective (c.xs.take w) key ≤ w := by",
      "  unfold objective", "  rw [takeAdjacent]", "  exact Nat.le_trans (countPPrefix _ _ _) (Nat.sub_le _ _)"]
  else if c.streak.isSome then
    lines := lines ++ [
      "have current : " ++ currentRun c "c.xs" l ++ " ≤ " ++ l ++ " := " ++
        (if c.pairRun then "currentPairRunPrefix _ _ _" else "sinceLastPrefix _ _ _"),
      "have small : objective (c.xs.take " ++ l ++ ") key ≤ " ++ l ++ " := by",
      "  unfold objective", if c.pairRun then "  apply longestPairRunPrefix" else "  apply longestRunPrefix"]
  else if c.sumWhere then
    lines := lines ++ ["have inputAt := List.getElem?_eq_getElem inRange"]
  else if c.seeded then
    -- A straight-line fold reads without first testing the element.
    -- A scan bound yields the precise checked arithmetic premise.
    lines := lines ++ [
      "have inputAt := List.getElem?_eq_getElem inRange",
      "try",
      "  have nextFits := foldPrefixFits c.xs _ key domain.2.2 (Nat.succ_le_of_lt inRange)",
      "  rw [foldStep _ _ _ inRange] at nextFits"]
  else if c.record then
    lines := lines ++ ["have small : objective (c.xs.take w) key ≤ w := by",
      "  rw [recordObjective]", "  apply recordPrefix"]
  else if c.flag then
    lines := lines ++ [
      "have small : objective (c.xs.take " ++ l ++ ") key ≤ 1 := by unfold objective; apply flagBound"]
  else if c.fold && !c.lastIndex then
    lines := lines ++ [
      "have small : objective (c.xs.take " ++ l ++ ") key ≤ " ++ l ++ " := by",
      "  unfold objective",
      if c.previous.isSome then "  apply transitionPrefix"
      else if c.suffix then "  first | apply lastEndPrefix | apply sinceLastPrefix"
      else "  first | apply countPrefix | apply countPPrefix"]
  return lines ++ (← discharge c 128 p.paths)

macro "scalar_return" : tactic =>
  `(tactic| (
    repeat first | apply Finishes.block | apply Finishes.leave
    apply Finishes.ret
    case read => scalar_sweep
    case same => first | rfl | omega | (split <;> omega) | fail "return value disagrees with the scan"
    case clean =>
      repeat first | apply Cleanup.params | apply Cleanup.scope | apply Cleanup.pending | apply Cleanup.again))

private def earlyProof (c : Candidate) (cond : Val) : Except String String := do
  let test ← conditionText c cond
  let adjacent := c.flow.locals.lookup c.flow.lo == some (.lit 1)
  let check := if adjacent then [
      "· intro j before inside",
      "  let w := j + 1",
      "  have left := List.getElem?_eq_getElem (show j < c.xs.length by omega)"]
    else ["· intro w before inside"]
  let actions := [
    "apply implementReturns selected (by rfl) (by decide)",
    "intro c key domain room",
    "unfold allowed at domain",
    "have bounded : Fits (objective c.xs key) := by",
    "  unfold objective",
    if adjacent then "  first | apply bitFits | (apply adjacentLeftFits; omega) | (apply adjacentRightFits; omega)"
    else "  first | apply bitFits | (apply findFits; omega) | (apply indexFits; omega)",
    "have arity : (layout c.base c.xs.length key).length = " ++ toString c.flow.params.length ++ " := rfl",
    "cpp_scalar_body",
    "repeat first | apply Finishes.block | (apply Finishes.setup (s := .seq _); cpp_scalar_run) | (apply Finishes.setup (s := .skip); cpp_scalar_run)",
    "unfold objective",
    if adjacent then "first | apply Finishes.adjacentLeft | apply Finishes.adjacentRight | apply Finishes.any | apply Finishes.all"
    else "first | apply Finishes.find | apply Finishes.index | apply Finishes.any | apply Finishes.all | fail \"early return requires a first-hit or flag objective\"",
    if adjacent then "apply AdjacentStops.run (inferred c.xs key)" else "apply Stops.run (inferred c.xs key)",
    "· rfl",
    "· intro w before",
    "  scalar_sweep"] ++ check ++ [
    "  have hit := List.getElem?_eq_getElem inside",
    "  simp only [Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]",
    "  apply Reads.rephrase (P := " ++ test ++ ")",
    if adjacent then "  · simp only [w, Nat.add_sub_cancel] <;> scalar_arith \"test must agree on the adjacent pair\""
    else "  · scalar_arith \"return test must agree with the stopping condition\"",
    "  · scalar_sweep",
    "· intro w inside",
    if adjacent then "  rw [ite_eq_left (show w < (c.xs.zip c.xs.tail).length by rw [adjacentLength]; omega)]; scalar_return"
    else "  scalar_return",
    "· intro w progress",
    if adjacent then "  have inside := adjacentInside progress"
    else "  have inside : w < c.xs.length := Nat.lt_of_lt_of_le progress List.findIdx_le_length",
    "  scalar_sweep",
    "  first | exact ⟨rfl, rfl⟩ | fail \"a miss must advance the cursor by one\"",
    "· scalar_return"]
  return String.intercalate "\n" (["set_option maxRecDepth 8192 in", "set_option maxHeartbeats 4000000 in",
    "theorem correct : spec := by"] ++ indent actions)

/-- Execute the addition before testing the inclusive prefix. The hit
    and miss paths use the same updated accumulator. -/
private def crossingProof (c : Candidate) (cond : Val) (total : String) : Except String String := do
  let test ← predicate (fun v => if v == .var total then
    pure "((c.xs.take (w+1)).foldl (· + ·) 0)" else value c v) cond
  let actions := [
    "apply implementReturns selected (by rfl) (by decide)",
    "intro c key domain room",
    "unfold allowed at domain",
    "have bounded : Fits (objective c.xs key) := by",
    "  unfold objective",
    "  apply indexFits",
    "  simpa using domain.1",
    "have arity : (layout c.base c.xs.length key).length = 3 := rfl",
    "cpp_scalar_body",
    "repeat first | apply Finishes.block | (apply Finishes.setup (s := .seq _); cpp_scalar_run) | (apply Finishes.setup (s := .skip); cpp_scalar_run)",
    "unfold objective",
    "apply Finishes.prefixIndex",
    "apply Stops.after (inferred c.xs key false) (inferred c.xs key true)",
    "· rfl",
    "· intro w before",
    "  rw [prefixCount]",
    "  scalar_sweep",
    "· intro w before inside",
    "  have add := prefixFits c.xs _ domain.2.2 before inside",
    "  rw [prefixCount] at inside",
    "  rw [prefixStep _ inside] at add",
    "  have inputAt := List.getElem?_eq_getElem inside",
    "  scalar_sweep",
    "  simp only [inferred, ↓reduceIte, prefixStep _ inside]",
    "  exact ⟨rfl, trivial⟩",
    "· intro w before inside",
    "  rw [prefixRead _ inside]",
    "  simp only [decide_eq_true_eq]",
    "  apply Reads.rephrase (P := " ++ test ++ ")",
    "  · scalar_arith \"return test disagrees with the prefix threshold\"",
    "  · scalar_sweep",
    "· intro w inside",
    "  scalar_return",
    "· intro w progress",
    "  have inside : w < c.xs.length := by rw [← prefixCount]; exact Nat.lt_of_lt_of_le progress List.findIdx_le_length",
    "  scalar_sweep",
    "  first | exact ⟨rfl, rfl⟩ | fail \"a miss must preserve the sum and advance the cursor\"",
    "· scalar_return"]
  return String.intercalate "\n" (["set_option maxRecDepth 8192 in", "set_option maxHeartbeats 4000000 in",
    "theorem correct : spec := by"] ++ indent actions)

/-- The induction cursor is the inclusive end. A hit returns the start.
    Eviction and addition have separate signed bounds through the hit. -/
private def windowFirstProof (c : Candidate) (phase hit : Val) (total : String) :
    Except String String := do
  let cursor := Val.var c.flow.lo
  let width := Val.var c.flow.arg
  let filling := phase == .op "<" cursor width || phase == .op ">" width cursor
  unless filling || phase == .op ">=" cursor width || phase == .op "<=" width cursor do
    throw "expected to split on cursor < width before testing a window"
  let .op "&&" ready matchesSum := hit | throw "expected a full-window guard and a sum comparison"
  let render := fun (v : Val) => do
    if v == .var total then return "(rollingSum c.xs key.toNat (w+1))"
    if v == cursor then return "(w : Int)"
    if v == .op "+" cursor (.lit 1) then return "((w : Int) + 1)"
    if v == .op "-" width (.lit 1) then return "(key - 1)"
    value c v
  let phaseTest ← predicate render phase
  let test := "(" ++ (← predicate render ready) ++ " ∧ " ++ (← predicate render matchesSum) ++ ")"
  let fill := [
    "intro early",
    "have slide := rollingFillStep c.xs key.toNat (j := w) (by omega) inRange",
    "rw [slide] at nextFits"]
  let shift := [
    "intro later",
    "have full : key.toNat ≤ w := by omega",
    "have outgoing := List.getElem?_eq_getElem (show w - key.toNat < c.xs.length by omega)",
    "have indexEq : (↑w : Int) - key = ↑(w - key.toNat) := by omega",
    "have removed : Fits (((c.xs.take w).drop (w+1-key.toNat)).sum) := safe.2 full",
    "rw [← rollingRemove _ _ positive full inRange] at removed",
    "have slide := rollingShiftStep _ _ full inRange",
    "rw [slide] at nextFits"]
  let close := [
    "scalar_sweep",
    "simp only [inferred, ↓reduceIte, slide]",
    "exact ⟨rfl, trivial⟩"]
  let (left,right) := if filling then (fill,shift) else (shift,fill)
  let actions := [
    "apply implementReturns selected (by rfl) (by decide)",
    "intro c key domain room",
    "unfold allowed at domain",
    "have positive : 0 < key.toNat := by omega",
    "have bounded : Fits (objective c.xs key) := windowAnswerFits c.xs key.toNat windowTest domain.1",
    "have arity : (layout c.base c.xs.length key).length = 3 := rfl",
    "cpp_scalar_body",
    "repeat first | apply Finishes.block | (apply Finishes.setup (s := .seq _); cpp_scalar_run) | (apply Finishes.setup (s := .skip); cpp_scalar_run)",
    "apply Finishes.windowIndex key.toNat windowTest",
    "apply Stops.after (inferred c.xs key false) (inferred c.xs key true)",
    "· simp only [inferred, Bool.false_eq_true, ↓reduceIte, rollingSum, List.take_zero, List.drop_nil, List.sum_nil]",
    "  rfl",
    "· intro w before",
    "  rw [List.length_range]",
    "  scalar_sweep",
    "· intro w before inRange",
    "  rw [List.length_range] at inRange",
    "  have visited : w < min c.xs.length (windowStop c.xs key.toNat windowTest + 1) := by",
    "    unfold windowStop; omega",
    "  have safe := domain.2.2.2 w (List.mem_range.mpr visited)",
    "  have inputAt := List.getElem?_eq_getElem inRange",
    "  have nextFits : Fits (rollingSum c.xs key.toNat (w+1)) := safe.1",
    "  unfold Fits at nextFits",
    "  scalar_sweep",
    "  apply Run.branch " ++ phaseTest,
    "  case guard => scalar_sweep",
    "  case positive =>"] ++ indent (indent (left ++ close)) ++
    ["  case negative =>"] ++ indent (indent (right ++ close)) ++ [
    "· intro w before inside",
    "  simp only [List.getElem_range, windowHit, windowTest, Bool.and_eq_true, decide_eq_true_eq]",
    "  rw [List.length_range] at inside",
    "  apply Reads.rephrase (P := " ++ test ++ ")",
    "  · scalar_arith \"test disagrees with the requested first full window\"",
    "  · scalar_sweep",
    "· intro w inside",
    "  rw [List.length_range] at inside",
    "  rw [ite_eq_left inside]",
    "  scalar_return",
    "· intro w progress",
    "  have inside := Nat.lt_of_lt_of_le progress List.findIdx_le_length",
    "  rw [List.length_range] at inside",
    "  scalar_sweep",
    "  first | exact ⟨rfl, rfl⟩ | fail \"a miss must advance and preserve the rolling sum\"",
    "· rw [List.length_range, ite_eq_right (Nat.lt_irrefl _)]",
    "  scalar_return"]
  return String.intercalate "\n" (["set_option maxRecDepth 8192 in", "set_option maxHeartbeats 4000000 in",
    "theorem correct : spec := by"] ++ indent actions)

private def proof (c : Candidate) : Except String String := do
  let p := c.flow
  let start ← values c p.locals
  let (test, breaks) ← match c.scan with
    | some (.windowFirst phase hit total) => return ← windowFirstProof c phase hit total
    | some (.crossing cond total) => return ← crossingProof c cond total
    | some (.returns cond _) => return ← earlyProof c cond
    | some (.breaks cond) => pure (some (← conditionText c cond), true)
    | some (.continues cond) => pure (some (← conditionText c cond), false)
    | none => pure (none, false)
  let loop := if breaks then "cpp_scalar_break " else if c.isFor then "cpp_scalar_for " else "cpp_scalar_loop "
  let mut exit := ["intro w valid done"]
  if c.twoEnds then
    exit := exit ++ ["have atEnd : " ++ (← coord c p.lo) ++ " = " ++ (← coord c p.hi) ++ " := by omega",
      "cpp_scalar_run", "rw [atEnd, List.take_append_drop]"]
  else if c.pairCount || c.argIndex then
    exit := exit ++ ["have atEnd : c.xs.length ≤ w := by omega",
      "cpp_scalar_run", "rw [List.take_of_length_le atEnd]"]
  else if c.fold then
    exit := exit ++ ["have atEnd : " ++ (← coord c p.lo) ++ " = c.xs.length := by omega",
      "cpp_scalar_run", "rw [atEnd, List.take_length]"]
  else exit := exit ++ ["cpp_scalar_run"]
  let subarrayBound := if c.headFold then "subarraySeedFits _ domain.2.1.1 domain.2.1.2"
    else "show Fits 0 by unfold Fits; decide"
  let actions := [
    "cpp_scalar_enter selected",
    "intro c key domain room",
    "unfold allowed at domain",
    if c.signed then "have bounded : Fits (objective c.xs key) := by"
    else if c.flag then "have bounded : objective c.xs key ≤ 1 := by"
    else "have bounded : objective c.xs key ≤ c.xs.length := by",
    if c.windowBest?.isSome then "  rw [windowObjective]"
    else if c.argIndex then "  rw [argObjective]"
    else if c.record then "  rw [recordObjective]" else "  unfold objective",
    if c.windowBest?.isSome then "  exact windowIndexFits _ _ _ _ domain.1"
    else if c.argIndex then "  apply argIndexBound"
    else if c.record then "  apply recordBound"
    else if c.distance then "  exact ⟨Int.le_trans (by decide : (-2147483648 : Int) ≤ 0) (distanceNonneg c.xs key " ++ toString c.previous.isSome ++ "), domain.2.2⟩"
    else if c.sumWhere then "  exact foldFits _ _ _ domain.2.2"
    else if c.lastIndex then "  apply lastIndexFits; omega"
    else if c.window.isSome then "  rw [windowBest_eq]; exact windowBestFits _ _ _ (by intros; omega) domain.2.2.2.1"
    else if c.excursion.isSome then "  exact foldMaxFits _ 0 (by unfold Fits; decide) domain.2.2"
    else if let some ⟨_, pick, _⟩ := c.subarray then
      "  exact " ++ (if pick == "max" then "foldMaxFits" else "foldMinFits") ++
        " _ _ (" ++ subarrayBound ++ ") (fun z hz => domain.2.2 z (List.mem_of_mem_tail hz))"
    else if c.headFold then "  first | exact headMinFits _ domain.2.1 domain.2.2 | exact headMaxFits _ domain.2.1 domain.2.2"
    else if c.balance.isSome then "  first | exact balanceMaxFits _ _ domain.2.2 | exact balanceMinFits _ _ domain.2.2"
    else if c.seeded then "  first | exact foldMaxFits _ _ domain.2.1 domain.2.2 | exact foldMinFits _ _ domain.2.1 domain.2.2 | exact foldFits _ _ _ domain.2.2"
    else if c.flag then "  apply flagBound"
    else if c.pairCount then "  apply pairCountBound"
    else if c.previous.isSome then "  apply transitionBound"
    else if c.pairRun then "  apply longestPairRunBound"
    else if c.streak.isSome then "  apply longestRunBound"
    else if c.suffix then "  first | apply lastEndBound | apply sinceLastBound"
    else "  first | apply countBound | apply countPBound | apply List.findIdx_le_length | omega",
    "have arity : (layout c.base c.xs.length key).length = " ++ toString p.params.length ++ " := rfl",
    "cpp_scalar_body"] ++
    (if c.headFold then ["have nonempty : 0 < c.xs.length := " ++
      (if c.subarray.isSome then "domain.2.1.1" else "domain.2.1"),
      "have firstRead := List.getElem?_eq_getElem nonempty"] else []) ++ [
    if c.lastIndex || c.windowBest?.isSome then "scalar_sweep" else "cpp_scalar_run",
    loop ++ "(inferred c.xs key) " ++ start,
    "all_goals simp only [inferred]"] ++
    (if c.argIndex then ["all_goals try solve | rw [argObjective, argIndexStart]; rfl"]
     else if c.windowBest?.isSome then
       ["case locals =>",
        "  have short : (c.xs.take 0).length < key.toNat := by simp; omega",
        "  rw [windowObjective, windowIndexShort _ _ _ _ short, windowShort _ _ _ short]",
        "  simp only [rollingSum, List.take_zero, List.drop_nil, List.sum_nil]; rfl"]
     else if c.window.isSome then
       ["case locals =>",
        "  have initial : objective (c.xs.take 0) key = 0 := by",
        "    unfold objective; rw [windowBest_eq]; apply windowShort; rw [List.take_zero, List.length_nil]; omega",
        "  rw [initial]; simp only [rollingSum, List.take_zero, List.drop_nil, List.sum_nil]; rfl"]
     else if c.balance.isSome then ["all_goals try solve | rw [show objective (c.xs.take 0) key = key by simp [objective]]; rfl"]
     else if c.headFold && c.subarray.isSome then
       let pick := c.subarray.get!.pick
       ["all_goals try solve | have start := subarrayStart c.xs " ++ pick ++
         " (by intro x; omega) nonempty; unfold objective; rw [start.1, start.2]; rfl"]
     else if c.headFold then ["all_goals try solve | unfold objective; (first | rw [headMinStart _ nonempty] | rw [headMaxStart _ nonempty]); rfl"]
     else if c.pairCount then ["all_goals try solve | unfold objective; rw [pairCountStart]; rfl"]
     else if c.twoEnds then ["all_goals try solve | rw [List.drop_length]; rfl"] else []) ++ [
    "· scalar_arith \"invariant initialization\"",
    "· intro w valid"] ++
    (if let some cond := test then ["  unfold objective at valid ⊢",
      if breaks then "  apply BreakTest.first" else "  apply Reads.scan",
      "  · omega", "  · scalar_sweep", "  · intro inside", "    have hit := List.getElem?_eq_getElem inside",
      if breaks then "    simp only [decide_eq_true_eq]" else "    simp only [decide_eq_false_iff_not]",
      "    apply Reads.rephrase (P := " ++ cond ++ ")",
      if breaks then "    · scalar_arith \"break must exit exactly on a hit\""
      else "    · scalar_arith \"short-circuit test must continue exactly on a miss\"",
      "    · first | (solve | scalar_sweep) | fail \"scan test must read the current index\""]
      else ["  scalar_sweep"]) ++
    ["·"] ++ indent (← propagate c) ++ ["·"] ++ indent exit
  return String.intercalate "\n" (["set_option maxRecDepth 8192 in", "set_option maxHeartbeats 4000000 in",
    "theorem correct : spec := by"] ++ indent actions)

initialize registerTraceClass `Theseus.scalar.infer

private def emit (s : String) : CommandElabM Unit := do
  trace[Theseus.scalar.infer] "{s}"
  LoopSyntax.emitCommand "scalar" s

elab "cpp_readonly " prog:ident key:str " requires " pre:term:arg " ensures " post:term:arg : command => do
  let selected := mkIdent `selected
  let layout := mkIdent `layout
  let allowed := mkIdent `allowed
  let objective := mkIdent `objective
  let spec := mkIdent `spec
  elabCommand (← `(def $selected := cpp_select% (definition $prog $key)))
  let c ← LoopSyntax.requirePlan "scalar inference" (propose (← analyze selected))
  let p := c.flow
  elabCommand (← `(def $allowed : List Int → Int → Prop := $pre))
  if c.signed then
    elabCommand (← `(def $objective : List Int → Int → Int := $post))
  else
    elabCommand (← `(def $objective : List Int → Int → Nat := $post))
  let binder := if p.arg.isEmpty then "_" else "x"
  emit (s!"def layout : Layout Int := layoutOf selected fun a n {binder} => [" ++
    layoutArgs p.params p.ptr p.len ++ "]")
  let n := Syntax.mkNumLit (toString p.slots)
  elabCommand (← `(abbrev $spec := Contract $prog $key $layout $allowed (fun _ => $n)
    (fun xs x => $objective xs x)))
  emit (← LoopSyntax.requirePlan "scalar inference" (annotation c))
  emit (← LoopSyntax.requirePlan "scalar inference" (proof c))

end Theseus.Framework.Buffer.Scalar.Flow

namespace Theseus.Framework.Buffer.Scalar.Flow
open Lean Elab Command

/-- The terminal scaffold provides selected, layout, allowed, objective and
    spec. Expose the same proof plan to authors as ordinary editable Lean.
    The preview alone provides no evidence for any generated condition. -/
elab "cpp_readonly_plan " sel:ident : command => do
  let candidate ← LoopSyntax.requirePlan "scalar inference" (propose (← analyze sel))
  let inv ← LoopSyntax.requirePlan "scalar inference" (annotation candidate)
  let script ← LoopSyntax.requirePlan "scalar inference" (proof candidate)
  logInfo m!"{(Json.mkObj [("candidate",toJson inv), ("script",toJson script)]).compress}"

elab "cpp_readonly_prove " sel:ident : command => do
  let candidate ← LoopSyntax.requirePlan "scalar inference" (propose (← analyze sel))
  emit (← LoopSyntax.requirePlan "scalar inference" (annotation candidate))
  emit (← LoopSyntax.requirePlan "scalar inference" (proof candidate))

end Theseus.Framework.Buffer.Scalar.Flow
