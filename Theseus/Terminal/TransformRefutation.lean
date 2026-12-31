import Theseus.Terminal.TransformInterview

/-! A mutable call witness must establish its execution, the set of allowed
    observations, and the negation of the requested contract together. -/
namespace Theseus.Terminal.Transform
open Lean Framework.Buffer

private def readExample (line : String) : Option Sample := do
  let "objective" :: xs :: k :: ys :: tail := line.trimAscii.toString.splitOn " " | none
  let key ← (← (← k.dropPrefix? "(").toString.dropSuffix? ")").toString.toInt?
  let result ← match tail with
    | [".unit",":=","by"] => some Json.null
    | ["(.num",n,":=","by"] => do pure (toJson (← (← n.dropSuffix? ")").toString.toNat?))
    | _ => none
  let row := obj [("xs",← (Json.parse xs).toOption), ("key",toJson key),
    ("after",← (Json.parse ys).toOption), ("expected",result)]
  (parseSample row).toOption

private def readVoidExample (line : String) : Option Sample := do
  let "theorem" :: _ :: ":" :: "allowed" :: xs :: "∧" :: ys :: _ := line.splitOn " " | none
  let after := (ys.dropPrefix "(").toString
  let row := obj [("xs", ← (Json.parse xs).toOption), ("after", ← (Json.parse after).toOption),
    ("expected",.null)]
  (parseSample row).toOption

/-- Re-render with the live layout and slot count. Even a custom suffix,
    different parameter order or new local must not change a reviewed claim. -/
def reviewed (source : String) (decl : Json) (fn : Func) : IO (Transform × List String × List Sample) := do
  let invalid := "Expected a generated transform with the same argument layout and slot count."
  let keyed := (rows decl "parameters").size == 3
  let returns := str decl "result" == "int"
  let marker := if keyed then "    objective " else "theorem Audit.sample"
  let lines := (source.splitOn "\n").filter (·.startsWith marker)
  unless lines.length ≤ 32 do reject "unsupported" invalid
  let some samples := lines.mapM (if keyed then readExample else readVoidExample) | reject "unsupported" invalid
  for kind in all do
    unless keyed == kind.isKeyed && returns == kind.returnsBoundary do continue
    unless samples.all kind.accepts do continue
    let template ← kind.prepare samples decl fn
    if template.spec == source then
      return (kind, ← IO.ofExcept (template.report.getObjValAs? (List String) "roles"), samples)
  reject "unsupported" invalid

/-- The reviewed examples retain full inputs, including scalar keys.
    Never treat a displayed partition ordering as the only legal output. -/
def Sample.input (s : Sample) : List Int × Int := (s.xs, s.result.key?.getD 0)

inductive SearchScope where
  | bounded (limit : Nat) (values : List Int)
  | examples (samples : List Sample)
  | boundaries (samples : List Sample)

def SearchScope.size (scope : SearchScope) (kind : Transform) : Nat :=
  match scope with
  | .examples samples | .boundaries samples => samples.length
  | .bounded limit values =>
    let keys := if kind.isKeyed then values.length else 1
    (List.range (limit+1)).foldl (fun n i => n + keys * values.length^i) 0

def SearchScope.fields : SearchScope → List (String × Json)
  | .examples _ => [("search",js "examples")]
  | .boundaries _ => [("search",js "boundaries")]
  | .bounded limit values => [("search",js "bounded"),("values",toJson values),("maxLength",toJson limit)]

def SearchScope.args : SearchScope → String × Json
  | .examples samples | .boundaries samples => ("examples",toJson (samples.map Sample.input))
  | .bounded limit values => (toString limit,toJson values)

inductive Prediction where
  | boundary (n : Nat)
  | cell (j : Nat) (values : List Int)
  | multiplicity (needle : Int) (n : Nat)

structure Witness where
  xs : List Int
  key : Int
  observed : Int
  prediction : Prediction

def Witness.label (w : Witness) : String :=
  match w.prediction with
  | .boundary _ => "return value"
  | .cell j _ => s!"cell {j}"
  | .multiplicity x _ => s!"count of {x}"

def Witness.json (w : Witness) (kind : Transform) : Json :=
  let key := if kind.isKeyed then [("key",toJson w.key)] else []
  let row := [("xs",toJson w.xs), ("observed",toJson w.observed)] ++ key
  match w.prediction with
  | .boundary n => obj (row ++ [("kind",js "boundary"),("expected",toJson n)])
  | .cell j ns => obj (row ++ [("kind",js "cell"),("expected",toJson ns),("index",toJson j)])
  | .multiplicity x n => obj (row ++ [("kind",js "multiplicity"),("expected",toJson n),("value",toJson x)])

/-- A single regression predicate for the caller's test runner. Only the
    witnessed projection is asserted. In particular a cell check must
    accept every value on the permitted side of an unordered partition. -/
def Witness.regression (w : Witness) (kind : Transform) (roles : List String) : String :=
  let types := roles.map fun role => if role == "data" then "int*" else "int"
  let args := roles.map fun role =>
    if role == "data" then "xs" else if role == "length" then toString w.xs.length else toString w.key
  let data := if w.xs.isEmpty then "0" else String.intercalate ", " (w.xs.map toString)
  let call := s!"transform({String.intercalate ", " args})"
  let check := match w.prediction with
    | .boundary n => s!"return {call} == {n};"
    | .cell j values =>
      let cases := values.map fun x => s!"xs[{j}] == {x}"
      s!"{call};\n    return {String.intercalate " || " cases};"
    | .multiplicity x n =>
      s!"{call};\n    int count = 0;\n    for (int item : xs) if (item == {x}) ++count;\n    return count == {n};"
  let result := if kind.returnsBoundary then "int" else "void"
  "inline bool theseus_regression(" ++ result ++ " (*transform)(" ++ String.intercalate ", " types ++ ")) {\n" ++
    "    int xs[] = {" ++ data ++ "};\n    " ++ check ++ "\n}\n"

/-- Recompute the expected observation from the reviewed requirement.
    Only accept a canonical disagreement on an input in the search domain. -/
private def Witness.decode? (row : Json) (kind : Transform) (admit : List Int → Int → Bool) :
    Option Witness := do
  let xs ← (row.getObjValAs? (List Int) "xs").toOption
  let k ← if kind.isKeyed then (row.getObjValAs? Int "key").toOption else some 0
  let z ← (row.getObjValAs? Int "observed").toOption
  guard (admit xs k)
  guard (kind != .sort012 || xs.all (fun x => 0 ≤ x && x ≤ 2))
  let obs := match kind with
    | .keyed mode op => Mutable.Observations.keyed xs (selects op k) (compacts mode)
    | .update op => Mutable.Observations.exactCells (op.output xs k)
    | .mapped op => Mutable.Observations.exactCells (op.output xs)
    | .reverse => Mutable.Observations.unkeyed xs false
    | .sort012 => Mutable.Observations.unkeyed xs true
  let prediction : Prediction ← match str row "kind" with
    | "boundary" => do
      let n : Nat ← obs.boundary
      guard (z != (n : Int))
      pure (.boundary n)
    | "cell" => do
      let j ← (row.getObjValAs? Nat "index").toOption
      guard (j < xs.length && !(obs.values j).contains z)
      pure (.cell j (obs.values j))
    | "multiplicity" => do
      let .keyed .partition _ := kind | none
      let x ← (row.getObjValAs? Int "value").toOption
      let n := xs.count x
      guard (xs.contains x && 0 ≤ z && z ≤ xs.length && z != (n : Int))
      pure (.multiplicity x n)
    | _ => none
  let w : Witness := ⟨xs,k,z,prediction⟩
  guard (w.json kind == row)
  return w

def Witness.read? (row : Json) (kind : Transform) (limit : Nat) (values : List Int) : Option Witness :=
  decode? row kind fun xs k =>
    xs.length ≤ limit && xs.all values.contains && (!kind.isKeyed || values.contains k)

/-- Bind a proposal to its complete input at the recorded position.
    Checking only membership in the union of all sample values would allow
    a new input assembled from unrelated rows. -/
def SearchScope.witness? (scope : SearchScope) (kind : Transform) (answer : Json) :
    Option (Witness × List (String × Json)) := do
  let row := field answer "witness"
  let tested ← (answer.getObjValAs? Nat "tested").toOption
  guard (0 < tested && tested ≤ scope.size kind)
  match scope with
  | .bounded limit values => return (← Witness.read? row kind limit values, [])
  | .examples samples | .boundaries samples =>
    let label := if let .boundaries _ := scope then "boundary" else "sample"
    let i := tested - 1
    let sample ← samples[i]?
    let w ← Witness.decode? row kind fun xs k => (xs,k) == sample.input
    return (w, [("origin",obj [(label,toJson i)])])

private def Witness.keyedProof (w : Witness) (mode : TransformMode) (op : Query.CountWhere.Op) : String :=
  let beginProof := "  rintro ys v ⟨n, eq, bound, "
  let p := s!"(fun x : Int => decide ({comparison op s!"({w.key} : Int)"}))"
  let norm := s!"by simpa only [{splitRules op}] using parts"
  if compacts mode then
    beginProof ++ "kept, tail⟩ len\n  have count := compact_boundary len bound kept\n" ++
      if let .boundary _ := w.prediction then "  rw [count] at eq\n  exact eq"
      else "  have out := compact_output len bound kept tail\n  rw [count] at out\n  rw [out]\n  decide"
  else
    beginProof ++ "perm, parts⟩ len\n" ++
      if let .multiplicity _ _ := w.prediction then "  rw [perm.count_eq]\n  decide"
      else if let .cell j _ := w.prediction then
        s!"  have ok := split_cell (p := {p}) (j := {j}) bound perm ({norm}) (by decide)
  have mem := List.mem_eraseDups.mpr ok
  exact mem"
      else
        s!"  have count := split_boundary (p := {p}) bound perm ({norm})
  rw [count] at eq
  exact eq"

/-- Only the exact regenerated spec and typed numeric literals enter these
    sources. Keep both the expected and actual observations in the lock. -/
def Witness.sources (w : Witness) (kind : Transform) (source digest : String)
    (fuel : Nat) : String × String :=
  let xs := (toJson w.xs).compress
  let input := s!"{xs} ({w.key})"
  let observation := match w.prediction with
    | .boundary n => s!"v = .num {n}"
    | .cell j ns => s!"cell ys {j} ∈ {(toJson ns).compress}"
    | .multiplicity x n => s!"(ys.count ({x}) : Int) = {n}"
  let (region, binder, premise) := match kind with
    | .update _ => (s!"outside {kind.frame} {input} ys → ", "frame", "frame ")
    | _ => ("", "_", "")
  let (suffix, result, extra, contradict, path) := match w.prediction with
    | .boundary _ => ("", s!"({w.observed})", "", "intro ys ok len
    exact absurd (Value.num.inj (prediction ys _ ok len)) (by decide)", ".2.2.2.2")
    | .cell j _ => ("At", s!"{j} ({w.observed})", " ?_", s!"intro ys v {binder} ok len seen
    have mem := prediction ys v {premise}ok len
    rw [seen] at mem
    exact absurd mem (by decide)", ".2.2.2.2.2")
    | .multiplicity x _ => ("Count", s!"({x}) ({w.observed})", " ?_", "intro ys v ok len seen
    rw [prediction ys v ok len] at seen
    exact absurd seen (by decide)", ".2.2.2.2.2")
  let update := kind.voidUpdate
  let pre := if kind.isKeyed then "allowed" else "(fun xs _ => allowed xs)"
  let post := if kind.isKeyed then "" else s!"
def objective : Mutable.Post := fun xs _ ys v => v = .unit ∧ ys = {update} xs
"
  let spec := "import Theseus.Framework.CountObservation\n" ++
    source.replace "def Claim (p : Program)" "def Requested (p : Program)" ++ s!"
-- Reviewed transform lock {digest}
namespace App
open Theseus Framework Framework.Buffer Framework.Buffer.Mutable Logic

def selected : Definition program := cpp_select% (definition program symbol)
{post}
def Prediction : Prop :=
  ∀ ys v, {region}objective {input} ys v → ys.length = ({xs} : List Int).length → {observation}

def Evidence : Prop :=
  Concrete.Disproves{suffix} selected {pre} {kind.frame} objective {input} {result}

def Claim (p : Program) : Prop :=
  ¬ Requested p ∧ Prediction ∧ Evidence

end App
"
  let plan := "((Flow.discover selected.fn).toOption.getD default)"
  let additional := if extra.isEmpty then "" else "  · decide\n"
  let predict := match kind with
    | .update op =>
      s!"  rintro ys v frame ⟨_,inside⟩ len
  have eq := (UpdateOp.output_iff {updateId op} (k := ({w.key})) len).mp ⟨frame,inside⟩
  rw [eq]
  decide"
    | .keyed mode op => w.keyedProof mode op
    | .reverse | .mapped _ => "  rintro ys v ⟨_, rfl⟩ _\n  decide"
    | .sort012 =>
      let sorted := (toJson ((representative kind w.xs 0).after)).compress
      s!"  rintro ys v ⟨_, rfl⟩ _
  have sorted : {sorted} = arranged {xs} := arranged_unique (by decide) (by decide)
  rw [← sorted]
  decide"
  let permit := if kind == .sort012 then "simp [allowed, Mutable.Elements]" else "unfold allowed; decide"
  let useClaim := if kind.isKeyed then "claim" else
    let same := match kind with
      | .mapped op => s!"MapOp.output_length {mapId op} xs"
      | .reverse => "List.length_reverse"
      | _ => "arranged_length xs"
    s!"Buffer.Contract.relational claim (fun _ _ _ => rfl) (fun xs _ => {same})"
  let proof := s!"import Spec
import Theseus.Framework.TransformBoundary
import Theseus.Framework.TransformVoid

namespace App
open Theseus Framework Framework.Buffer Framework.Buffer.Mutable Logic

theorem prediction : Prediction := by
{predict}

theorem evidence : Evidence := by
  refine Concrete.checked{suffix} {fuel} {plan} rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_{extra}
  repeat' first
    | apply List.Forall₂.nil
    | apply List.Forall₂.cons
    | exact Eval.cast (Eval.var rfl) (by decide) rfl
    | exact Eval.lit
  · unfold Fits; decide
  · {permit}
  · decide
  · decide
  · decide
{additional}  · decide +kernel
  · {contradict}

theorem result : Claim program := by
  refine ⟨?_, prediction, evidence⟩
  intro claim
  exact evidence{path} ⟨{plan}, rfl, {useClaim}⟩

end App
"
  (spec,proof)

end Theseus.Terminal.Transform
