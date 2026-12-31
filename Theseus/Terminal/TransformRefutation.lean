import Theseus.Terminal.TransformInterview

/-! A mutable call witness must establish its execution, the set of allowed
    observations, and the negation of the requested contract together. -/
namespace Theseus.Terminal.Transform
open Lean Framework.Buffer

private def readExample (line : String) : Option Sample := do
  let ["objective",xs,k,ys,"(.num",n,":=","by"] := line.trimAscii.toString.splitOn " " | none
  let key ← (← (← k.dropPrefix? "(").toString.dropSuffix? ")").toString.toInt?
  let result ← (← n.dropSuffix? ")").toString.toNat?
  let row := obj [("xs",← (Json.parse xs).toOption), ("key",toJson key),
    ("after",← (Json.parse ys).toOption), ("expected",toJson result)]
  (parseSample row).toOption

/-- Re-render with the live layout and slot count. Even a custom suffix,
    different parameter order or new local must not change a reviewed claim. -/
def reviewed (source : String) (decl : Json) (fn : Func) : IO (Query.CountWhere.Op × List String) := do
  let invalid := "Expected a generated keyed transform with the same argument layout and slot count."
  let lines := (source.splitOn "\n").filter (·.startsWith "    objective ")
  unless lines.length ≤ 32 do reject "unsupported" invalid
  let some samples := lines.mapM readExample | reject "unsupported" invalid
  for kind in all do
    let .keyed op := kind | continue
    unless samples.all kind.accepts do continue
    let template ← kind.prepare samples decl fn
    if template.spec == source then
      return (op, ← IO.ofExcept (template.report.getObjValAs? (List String) "roles"))
  reject "unsupported" invalid

structure Witness where
  xs : List Int
  key : Int
  observed : Int
  index : Option Nat

private def Witness.prediction (w : Witness) (op : Query.CountWhere.Op) : Nat ⊕ List Int :=
  let p := selects op w.key
  let kept := w.xs.filter p
  let n := kept.length
  match w.index with
  | none => .inl n
  | some j =>
    let values := if compacts op then (kept ++ w.xs.drop n)[j]?.toList
      else if j < n then kept else w.xs.filter (!p ·)
    .inr values.eraseDups

def Witness.json (w : Witness) (op : Query.CountWhere.Op) : Json :=
  let row := [("xs",toJson w.xs), ("key",toJson w.key), ("observed",toJson w.observed)]
  match w.prediction op with
  | .inl n => obj (row ++ [("kind",js "boundary"),("expected",toJson n)])
  | .inr ns => obj (row ++ [("kind",js "cell"),("expected",toJson ns),("index",toJson w.index)])

/-- A single regression predicate for the caller's test runner. Only the
    witnessed projection is asserted. In particular a cell check must
    accept every value on the permitted side of an unordered partition. -/
def Witness.regression (w : Witness) (op : Query.CountWhere.Op) (roles : List String) : String :=
  let types := roles.map fun role => if role == "data" then "int*" else "int"
  let args := roles.map fun role =>
    if role == "data" then "xs" else if role == "length" then toString w.xs.length else toString w.key
  let data := if w.xs.isEmpty then "0" else String.intercalate ", " (w.xs.map toString)
  let call := s!"transform({String.intercalate ", " args})"
  let check := match w.prediction op with
    | .inl n => s!"return {call} == {n};"
    | .inr values =>
      let cases := values.map fun x => s!"xs[{w.index.getD 0}] == {x}"
      s!"{call};\n    return {String.intercalate " || " cases};"
  "inline bool theseus_regression(int (*transform)(" ++ String.intercalate ", " types ++ ")) {\n" ++
    "    int xs[] = {" ++ data ++ "};\n    " ++ check ++ "\n}\n"

def Witness.read? (row : Json) (op : Query.CountWhere.Op) (limit : Nat) (values : List Int) :
    Option Witness := do
  let xs ← (row.getObjValAs? (List Int) "xs").toOption
  let k ← (row.getObjValAs? Int "key").toOption
  let z ← (row.getObjValAs? Int "observed").toOption
  let index := (row.getObjValAs? Nat "index").toOption
  guard (xs.length ≤ limit && (k :: xs).all values.contains && !index.any (· ≥ xs.length))
  let w : Witness := ⟨xs,k,z,index⟩
  guard (w.json op == row)
  return w

private def Witness.predictProof (w : Witness) (op : Query.CountWhere.Op) : String :=
  let beginProof := "  rintro ys v ⟨n, eq, bound, "
  let p := s!"(fun x : Int => decide ({comparison op s!"({w.key} : Int)"}))"
  let norm := "by simpa only [Each, decide_eq_true_eq, decide_eq_false_iff_not, Int.not_lt, Int.not_le] using parts"
  if compacts op then
    beginProof ++ "kept, tail⟩ len\n  have count := compact_boundary len bound kept\n" ++
      if w.index.isNone then "  rw [count] at eq\n  exact eq"
      else "  have out := compact_output len bound kept tail\n  rw [count] at out\n  rw [out]\n  decide"
  else
    beginProof ++ "perm, parts⟩ len\n" ++
      if let some j := w.index then
        s!"  have ok := split_cell (p := {p}) (j := {j}) bound perm ({norm}) (by decide)
  have mem := List.mem_eraseDups.mpr ok
  exact mem"
      else
        s!"  have count := split_boundary (p := {p}) bound perm ({norm})
  rw [count] at eq
  exact eq"

/-- Only the exact regenerated spec and typed numeric literals enter these
    sources. Keep both the expected and actual observations in the lock. -/
def Witness.sources (w : Witness) (op : Query.CountWhere.Op) (source digest : String)
    (fuel : Nat) : String × String :=
  let xs := (toJson w.xs).compress
  let input := s!"{xs} ({w.key})"
  let observation := match w.prediction op with
    | .inl n => s!"v = .num {n}"
    | .inr ns => s!"cell ys {w.index.getD 0} ∈ {(toJson ns).compress}"
  let (atCell, result, extra, contradict, path) := match w.index with
    | none => ("", s!"({w.observed})", "", "intro ys ok len
    exact absurd (Value.num.inj (prediction ys _ ok len)) (by decide)", ".2.2.2.2")
    | some j => ("At", s!"{j} ({w.observed})", " ?_", "intro ys v _ ok len seen
    have mem := prediction ys v ok len
    rw [seen] at mem
    exact absurd mem (by decide)", ".2.2.2.2.2")
  let spec := "import Theseus.Framework.DiscoverConcrete\n" ++
    source.replace "def Claim (p : Program)" "def Requested (p : Program)" ++ s!"
-- Reviewed transform lock {digest}
namespace App
open Theseus Framework Framework.Buffer Framework.Buffer.Mutable Logic

def selected : Definition program := cpp_select% (definition program symbol)

def Prediction : Prop :=
  ∀ ys v, objective {input} ys v → ys.length = ({xs} : List Int).length → {observation}

def Evidence : Prop :=
  Concrete.Disproves{atCell} selected allowed allCells objective {input} {result}

def Claim (p : Program) : Prop :=
  ¬ Requested p ∧ Prediction ∧ Evidence

end App
"
  let plan := "((Flow.discover selected.fn).toOption.getD default)"
  let cellBound := if w.index.isSome then "  · decide\n" else ""
  let proof := s!"import Spec
import Theseus.Framework.TransformBoundary

namespace App
open Theseus Framework Framework.Buffer Framework.Buffer.Mutable Logic

theorem prediction : Prediction := by
{w.predictProof op}

theorem evidence : Evidence := by
  refine Concrete.checked{atCell} {fuel} {plan} rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_{extra}
  repeat' first
    | apply List.Forall₂.nil
    | apply List.Forall₂.cons
    | exact Eval.cast (Eval.var rfl) (by decide) rfl
    | exact Eval.lit
  · unfold Fits; decide
  · unfold allowed; decide
  · decide
  · decide
  · decide
{cellBound}  · decide +kernel
  · {contradict}

theorem result : Claim program := by
  refine ⟨?_, prediction, evidence⟩
  intro claim
  exact evidence{path} ⟨{plan}, rfl, claim⟩

end App
"
  (spec,proof)

end Theseus.Terminal.Transform
