import Theseus.Terminal.Transform

/-! Select a mutable relation from complete before/after examples before
    reading a compilation database. The chosen relation still needs a proof. -/
namespace Theseus.Terminal.Transform
open Lean

def parseSample (row : Json) : Except String Sample := do
  let xs : List Int ← fromJson? (← row.getObjVal? "xs")
  let ys : List Int ← fromJson? (← row.getObjVal? "after")
  let value ← row.getObjVal? "expected"
  let keyed := (row.getObjVal? "key").isOk
  unless (← row.getObj?).size == (if keyed then 4 else 3) do
    throw "Use only xs, after, expected and an optional key"
  unless xs.length ≤ 16 && xs.length == ys.length do
    throw "Supply the complete buffer before and after the call, with equal lengths up to 16"
  let fits := fun (x : Int) => decide (-2147483648 ≤ x ∧ x ≤ 2147483647)
  unless xs.all fits && ys.all fits do throw "Every cell must be a signed 32-bit integer"
  unless keyed do
    unless value.isNull do throw "A void operation needs expected null. For an integer result include the key."
    return ⟨xs,ys,.plain⟩
  let key ← (← row.getObjVal? "key").getInt?
  unless fits key do throw "The key must be a signed 32-bit integer"
  if value.isNull then return ⟨xs,ys,.write key⟩
  let .ok n := value.getNat? | throw "Supply null or a nonnegative returned boundary with the key"
  unless n ≤ xs.length do throw "The returned boundary exceeds the buffer length"
  return ⟨xs,ys,.boundary key n⟩

def Sample.json (s : Sample) : Json :=
  let base := [("xs",toJson s.xs), ("after",toJson s.after)]
  match s.result with
  | .write k => obj (("key",toJson k) :: ("expected",.null) :: base)
  | .plain => obj (("expected",.null) :: base)
  | .boundary k n => obj (("key",toJson k) :: ("expected",toJson n) :: base)

/-- One possible answer for each operation. Stable partitions are convenient
    to display. Acceptance uses the full relation and allows other orders. -/
def representative (kind : Transform) (xs : List Int) (k : Int) : Sample :=
  match kind with
  | .reverse => ⟨xs,xs.reverse,.plain⟩
  | .update op => ⟨xs,op.output xs k,.write k⟩
  | .mapped op => ⟨xs,op.output xs,.plain⟩
  | .sort012 => ⟨xs,xs.mergeSort (fun x y => decide (x ≤ y)),.plain⟩
  | .keyed mode op =>
    let p := selects op k
    let left := xs.filter p
    let right := if compacts mode then xs.drop left.length else xs.filter (!p ·)
    ⟨xs,left ++ right,.boundary k left.length⟩

/-- Compact, deterministic calls covering each contract's domain edges.
    They depend only on the requested operation. In particular, partition
    results below are examples, never a requirement on the order. -/
def boundarySamples (kind : Transform) : List Sample :=
  let lo : Int := -2147483648
  let hi : Int := 2147483647
  let cases : List (List Int × Int) := match kind with
    | .sort012 => [[],[0],[1],[2],[2,1],[2,0,2,1]].map (·,0)
    | .mapped .pairMin | .mapped .pairMax | .mapped .markRise | .mapped .markFall
    | .mapped .markChange | .mapped .markEqual =>
      [[],[0],[-1],[7,7],[lo,hi],[hi,lo],[1,0,1],[hi,-1,0,lo],[3,2,1],[1,2,3]].map (·,0)
    | .reverse | .mapped _ => [[],[0],[-1],[lo,hi],[1,0,1],[hi,-1,0,lo]].map (·,0)
    | .update .zeroPrefix | .update .indexPrefix | .update .zeroSuffix | .update .indexSuffix =>
      [([],0),([7],0),([7],1)] ++ [-1,0,1,2,3,4,lo,hi].map ([7,8,9],·)
    | .update _ | .keyed .. =>
      [([],0),([-1],0),([0],0),([1],0),([0,0],0),([1,0,-1,0],0),
       ([lo,hi],lo),([hi,lo],hi),([lo,0,hi],-1)]
  cases.map fun (xs,k) => kind.representative xs k

def boundaryExamples (kind : Transform) : List Json :=
  kind.boundarySamples.map Sample.json

private def questionKey : Transform → Int
  | .update _ => updateKey
  | _ => probeKey

/-- A diagnostic input on which leaving the buffer alone would violate
    the contract, even with the correct return. Never add it to a spec
    without the author's choice. -/
def effectExample (kind : Transform) : Sample :=
  let xs := match kind with
    | .update _ => updateEffectProbe
    | .mapped .rectify => kind.searchValues
    | _ => if kind.pairRule?.isSome then Framework.Buffer.Mutable.PairCoverage.completeProbe else probe
  kind.representative xs kind.questionKey

private def questionCells : Transform → List Int
  | .update _ => updateProbe
  | .keyed .. => probe
  | _ => plainProbe

/-- A single array valid for sort-012 cannot distinguish every scalar
    update. Choose the interview input by the signature, before seeing
    the result or the implementation. -/
private def question (choices : List Transform) : Json :=
  let inputs := (choices.map fun kind =>
    let key := if kind.isKeyed then [("key",toJson kind.questionKey)] else []
    obj ([("xs",toJson kind.questionCells), ("returnsBoundary",toJson kind.returnsBoundary)] ++ key)).eraseDups
  let answers := choices.map fun kind =>
    let sample := kind.representative kind.questionCells kind.questionKey
    obj [("contracts",toJson [kind.name]), ("example",sample.json)]
  -- Retain the original fields for clients asking about the two older signatures.
  let current := match inputs with
    | [single] => without single ["returnsBoundary"]
    | _ => obj [("xs",toJson probe)]
  current.mergeObj (obj [("inputs",toJson inputs), ("answers",toJson answers), ("maxRemaining",toJson 1)])

/-- Explain a rejection against the *remaining* candidates. A representative
    partition is never reported as the only possible output. -/
private def mismatch (kind : Transform) (s : Sample) : Json := Id.run do
  let base := [("name",js kind.name)]
  let failure := fun msg => obj (("reason",js msg) :: base)
  if kind.isKeyed != s.result.key?.isSome || kind.returnsBoundary != s.result.hasBoundary then
    return failure "signature"
  let k := s.result.key?.getD 0
  let candidate := kind.representative s.xs k
  if !kind.accepts candidate then return failure "outside_domain"
  let detail := fun msg => obj (("reason",js msg) :: ("example",candidate.json) :: base)
  if let .update op := kind then
    let wrong := (s.after.zip candidate.after).zipIdx.filter fun ((x,y),_) => x != y
    let outside := wrong.find? fun (_,j) => !(decide (op.writes s.xs k j))
    if let some ((x,y),j) := outside.orElse (fun _ => wrong.head?) then
      let reason := if outside.isSome then "outside_frame" else "contents"
      return (detail reason).mergeObj (obj [("index",toJson j),("observed",toJson x),("expected",toJson y)])
  let .keyed mode _ := kind | return detail "contents"
  let .boundary _ n := s.result | return failure "signature"
  if candidate.result != s.result then return detail "boundary"
  if compacts mode then
    if s.after.take n != candidate.after.take n then return detail "stable_prefix"
    return detail "unchanged_suffix"
  if ¬ s.after.Perm s.xs then return detail "multiplicity"
  return detail "partition_side"

private structure Interview where
  choices : List Transform
  samples : List Sample

private def matchSamples (kind : Option Transform) (data : Array Json) (pool := all) : IO Interview := do
  let mut choices := kind.map (fun op => [op]) |>.getD pool
  let mut samples := #[]
  for (row,i) in data.zipIdx do
    let sample ← match parseSample row with
      | .error why => reject "invalid_input" s!"Example {i}. {why}" [("index",toJson i)]
      | .ok s => pure s
    let remaining := choices.filter (·.accepts sample)
    if remaining.isEmpty then
      reject "inconsistent" s!"Example {i} rules out every remaining transformation."
        [("family",js "transform"), ("index",toJson i), ("sample",sample.json),
         ("predictions",toJson (choices.map (·.mismatch sample)))]
    choices := remaining
    samples := samples.push sample
  return ⟨choices,samples.toList⟩

private def Interview.fields (a : Interview) : List (String × Json) :=
  [("family",js "transform"), ("examples",toJson a.samples.length), ("profile",js "library"),
    ("candidates",toJson (a.choices.map name))]

private def Interview.ask (a : Interview) : List (String × Json) :=
  [("decision",js "ambiguous"), ("question",question a.choices),
   ("next",js "Choose question.inputs by signature. Supply the full resulting array and return value. Each partition shows one legal ordering.")] ++ a.fields

def suggestedExamples (kind : Transform) : List Json :=
  let inputs := match kind with
    | .mapped .rectify => [plainProbe,kind.searchValues]
    | .mapped .markRise | .mapped .markFall | .mapped .markChange | .mapped .markEqual =>
      [plainProbe,[7,7]]
    | .update .zeroKey => [updateProbe,[updateKey,1,updateKey]]
    | _ => [kind.questionCells]
  inputs.map fun xs => (kind.representative xs kind.questionKey).json

def suggestRows (kind : Option Transform) (file : Option String) (data : Array Json) (pool := all) :
    IO (Json × Option Selection) := do
  let a ← matchSamples kind data pool
  let [chosen] := a.choices | return (status "suggestions" a.ask,none)
  let args := ["--transform",chosen.name] ++ file.toList.flatMap (fun f => ["--examples",f])
  let report := status "suggestions" (a.fields ++ chosen.metadata ++ chosen.exampleMetadata a.samples ++ [
    ("name",js chosen.name), ("decision",js (if kind.isSome then "explicit" else "unique")),
    ("domain",js chosen.domain), ("objective",js chosen.description), ("arguments",toJson args),
    ("effectExample",chosen.effectExample.json),
    ("suggestedExamples",toJson chosen.suggestedExamples), ("boundaryExamples",toJson chosen.boundaryExamples),
    ("next",js s!"Review --transform {chosen.name} with start --preview and the same examples.")])
  return (report,some (.transform chosen a.samples))

def suggest (kind : Option Transform) (file : Option String) (pool := all) : IO Json := do
  return (← suggestRows kind file (← readExampleRows file) pool).1

def resolve (kind : Option Transform) (file : Option String) : IO Selection := do
  let a ← matchSamples kind (← readExampleRows file)
  let [chosen] := a.choices
    | reject "ambiguous_contract" "Several transformations match. No files generated." a.ask
  return .transform chosen a.samples

end Theseus.Terminal.Transform
