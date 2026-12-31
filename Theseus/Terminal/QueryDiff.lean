import Theseus.Terminal.QueryExamples

/-! Compare generated statements as data. Do not compile either file,
    consult an implementation or accept arbitrary Lean fragments. -/
namespace Theseus.Terminal.Query
open Lean System

open Operation (answer)

private def readDraft (path : FilePath) : IO Reviewed := do
  unless ← path.pathExists do reject "missing_input" s!"Missing {path}"
  let some query := reviewed? (← IO.FS.readFile path)
    | reject "unsupported" s!"Expected a complete generated query spec in {path}"
  for (row, i) in query.samples.zipIdx do
    let value := answer query.op row.xs row.key
    unless value == row.expected do
      reject "inconsistent" s!"Example {i} disagrees with the contract in {path}"
        [("index",toJson i), ("expected",toJson row.expected), ("predicted",toJson value)]
  return query

private def describe (query : Reviewed) : Json :=
  let examples := query.samples.map fun row =>
    obj [("xs",toJson row.xs), ("key",toJson row.key), ("expected",toJson row.expected)]
  obj [("name",js query.op.name), ("domain",js query.op.domain),
    ("objective",js query.op.objective), ("roles",toJson query.roles),
    ("slots",toJson query.slots), ("examples",toJson examples)]

private def observation (before after : Operation) (xs : List Int) (key : Int) : Json :=
  obj [("xs",toJson xs), ("key",toJson key),
    ("before",toJson (answer before xs key)), ("after",toJson (answer after xs key))]

private inductive ReturnClass where
  | scan (mode : Scan)
  | extremum (kind : Extremum)
  | arithmetic (kind : QueryBridge.Arithmetic)
  | excursion (kind : QueryBridge.Excursion)
  | distance (mode : QueryBridge.Distance)
  | crossing (mode : QueryBridge.Crossing)
  | window (mode : WindowMode)
  | sumWhere
  | indexWhere
  | transition
  | records
  | pairCount
  | pairRun
  | argExtremum
  | unseeded
  | subarray (kind : Extremum) (nonempty : Bool)
  | adjacent
  | order
  deriving BEq

/-- Named queries reduce to counts on their own domain. For another
    scan, use its corresponding coverage theorem on signed inputs. -/
private def comparisonClass : Operation → ReturnClass
  | .named _ => .scan .count
  | .filtered mode _ => .scan mode.comparisonClass
  | .extremum kind => .extremum kind
  | .arithmetic kind => .arithmetic kind
  | .excursion kind => .excursion kind
  | .window kind => .window kind
  | .distance mode => .distance mode
  | .crossing mode => .crossing mode
  | .sumWhere _ => .sumWhere
  | .indexWhere _ | .lastIndexWhere _ => .indexWhere
  | .transition _ => .transition
  | .records _ => .records
  | .pairCount _ => .pairCount
  | .pairRun _ => .pairRun
  | .argExtremum _ => .argExtremum
  | .unseeded _ => .unseeded
  | .subarray k n => .subarray k n
  | .adjacent .. => .adjacent
  | .order .. => .order

-- Every admitted filtered sum has signed inputs and a valid length.
private def admitsAllSigned : Operation → Bool
  | .named k => !k.sorted
  | .filtered .. | .extremum _ | .indexWhere _ | .lastIndexWhere _ | .transition _ | .records _ | .adjacent .. | .order .. | .pairCount _ | .pairRun _ | .argExtremum _ => true
  | _ => false

/-- A comparison depends only on whether the total is below, at or
    above the key. A broader hit test can only shorten the checked prefix. -/
private def crossingImplies (a b : QueryBridge.Crossing) : Bool :=
  [-1, 0, 1].all fun z => !a.hit 0 z || b.hit 0 z

private theorem crossingImplies_sound (a b : QueryBridge.Crossing) (key total : Int) :
    crossingImplies a b → a.hit key total → b.hit key total := by
  cases a <;> cases b <;> simp +decide [QueryBridge.Crossing.hit] <;> omega

/-- An inversion separates sorted and unsorted domains. A key just
    outside the int32 range separates bounded and unbounded modeled
    arguments. The final two probes overflow only the sum and only
    the product respectively. These are specification probes, never C++ calls. -/
private def domainChanges (before after : Operation) : String × Json × Json := Id.run do
  -- FilterCoverage.sum_no_mismatch_iff and sum_domain_iff cover the
  -- intermediate totals as well as the result, even for a zero hit.
  if let (.sumWhere a, .sumWhere b) := (before, after) then
    if CountWhere.sameSum a b then return ("same", .null, .null)
  let filtered := before.sumWhere?.isSome || after.sumWhere?.isSome
  let subarray := before.subarray?.isSome || after.subarray?.isSome
  let excursion := before.excursion?.isSome || after.excursion?.isSome
  let crossing := before.crossing?.isSome || after.crossing?.isSome
  let distance := before.distance?.isSome || after.distance?.isSome
  let window := before.window?.isSome || after.window?.isSome
  let extra := if filtered || subarray || excursion || window || distance || crossing then before.orderProbes ++ after.orderProbes else []
  -- A nonempty extremum ignores the logical key but excludes the empty slice.
  let nonempty := if before.requiresNonempty || after.requiresNonempty then
      [([],0),([1],2147483648)] else []
  let probes : List (List Int × Int) :=
    nonempty ++ [([1,0],0), ([],2147483648), ([1],2147483647), ([2],1073741824)] ++ extra
  let lost := probes.find? fun (xs,k) => (before.answer xs k).isSome && (after.answer xs k).isNone
  let gained := probes.find? fun (xs,k) => (before.answer xs k).isNone && (after.answer xs k).isSome
  let report := fun (p : List Int × Int) => observation before after p.1 p.2
  -- For a shared direction, both variants check the same additions.
  -- Across unrelated arithmetic families a finite probe set can show
  -- incomparability, but cannot certify containment on its own.
  -- prefixSafe_weaken applies whenever one hit predicate implies the other.
  let comparable := match before, after with
    | .subarray a _, .subarray b _ => a == b
    | .crossing a, .crossing b => crossingImplies a b || crossingImplies b a
    | _, _ => !subarray && !excursion && !window && !filtered && !distance && !crossing
  match lost, gained with
  | some x, some y => return ("incomparable", report x, report y)
  | some x, none =>
    let relation := if comparable || admitsAllSigned before then "narrower" else "unresolved"
    return (relation, report x, .null)
  | none, some y =>
    let relation := if comparable || admitsAllSigned after then "wider" else "unresolved"
    return (relation, report y, .null)
  | none, none =>
    let relation := if comparable || before.domain == after.domain then "same" else "unresolved"
    return (relation, .null, .null)

def diffQuery (beforeFile afterFile : FilePath) : IO Json := do
  let before ← readDraft beforeFile
  let after ← readDraft afterFile
  let a := describe before
  let b := describe after
  let fields := ["domain","objective","roles","slots","examples"]
  let changes := fields.filter fun k => field a k != field b k ||
    (k == "objective" && before.op.name != after.op.name)
  let (domain,domainWitness,reverseWitness) := domainChanges before.op after.op
  let probes := CountWhere.probes (before.op.clauses ++ after.op.clauses)
  let singles := probes.map fun (x,k) => ([x],k)
  -- First and last indices agree on all singletons for identical filters.
  -- Equality on [x,x] over all joint boundaries forces both predicates
  -- to be empty in the mixed case (FilterCoverage.first_last_no_mismatch_iff).
  let duplicates := match before.op.indexWhere?, after.op.indexWhere? with
    | some (a,_), some (b,_) => if a == b then [] else probes.map fun (x,k) => ([x,x],k)
    | _, _ => []
  let inputs := singles ++ duplicates ++ before.op.orderProbes ++ after.op.orderProbes
  let mismatch := inputs.find? fun (xs,k) =>
    let a := answer before.op xs k
    let b := answer after.op xs k
    a.isSome && b.isSome && a != b
  let returnWitness := match mismatch with
    | some (xs,k) => observation before.op after.op xs k
    | none => Json.null
  let comparison := if mismatch.isSome then "different"
    else if comparisonClass before.op == comparisonClass after.op then "same_on_shared_int32"
    else "unresolved"
  let conflicts := before.samples.zipIdx.filterMap fun (row,i) =>
    if answer after.op row.xs row.key == row.expected then none
    else some ((observation before.op after.op row.xs row.key).setObjVal! "index" (toJson i))
  let delta := (after.slots : Int) - (before.slots : Int)
  let message := if changes.isEmpty then "Identical generated specifications."
    else s!"Review changes to {String.intercalate ", " changes}. No proof was checked."
  return status (if changes.isEmpty then "query_unchanged" else "query_changed")
    [("scope",js "spec-only"), ("changes",toJson changes), ("domain",js domain),
     ("before",a), ("after",b), ("domainWitness",domainWitness), ("reverseDomainWitness",reverseWitness),
     ("returnWitness",returnWitness),
     ("returnComparison",js comparison), ("slotDelta",toJson delta),
     ("exampleConflicts",toJson conflicts), ("message",js message)]

end Theseus.Terminal.Query
