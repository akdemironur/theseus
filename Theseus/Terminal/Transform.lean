import Theseus.Framework.MutableFlow
import Theseus.Framework.TransformCheck
import Theseus.Terminal.Query

/-! Mutable calls return ownership of the updated slice. Their postconditions
    and proof boundary are separate from the read-only query protocol. -/
namespace Theseus.Terminal
open Lean Framework.Buffer

inductive Transform where
  | reverse | sort012 | keyed (op : Query.CountWhere.Op)
  deriving BEq

inductive Selection where
  | draft
  | query (intent : Query.Intent)
  | transform (kind : Transform)

namespace Transform

def probe : List Int := [0,1,2]
def probeKey : Int := 1

def all : List Transform :=
  [.reverse, .sort012, .keyed .ne, .keyed .eq, .keyed .lt, .keyed .le, .keyed .gt, .keyed .ge]

def name : Transform → String
  | .reverse => "reverse"
  | .sort012 => "sort-012"
  | .keyed .ne => "remove-key"
  | .keyed .eq => "keep-key"
  | .keyed .lt => "partition-lt"
  | .keyed .le => "partition-le"
  | .keyed .gt => "partition-gt"
  | .keyed .ge => "partition-ge"

def parse (s : String) : IO Transform := do
  let some kind := all.find? (·.name == s)
    | reject "invalid_input" s!"Use --transform with one of {String.intercalate ", " (all.map name)}."
  return kind

def isKeyed : Transform → Bool
  | .keyed _ => true
  | _ => false

/-- The optional pair is the scalar argument and the returned boundary.
    A void transform has neither. -/
structure Sample where
  xs : List Int
  after : List Int
  result : Option (Int × Nat)

def selects : Query.CountWhere.Op → Int → Int → Bool
  | .ne, k, x => decide (x ≠ k)
  | .eq, k, x => decide (x = k)
  | .lt, k, x => decide (x < k)
  | .le, k, x => decide (x ≤ k)
  | .gt, k, x => decide (k < x)
  | .ge, k, x => decide (k ≤ x)

def compacts (op : Query.CountWhere.Op) : Bool := op == .ne || op == .eq

/-- A partition can have many valid outputs. Test the relation directly. -/
def accepts (kind : Transform) (sample : Sample) : Bool :=
  match kind, sample.result with
  | .reverse, none => sample.after == sample.xs.reverse
  | .sort012, none => sample.xs.all (fun x => 0 ≤ x && x ≤ 2) &&
      sample.after == sample.xs.mergeSort (fun x y => decide (x ≤ y))
  | .keyed op, some (k,n) =>
    let check := if compacts op then Mutable.matchesCompact else Mutable.matchesSplit
    check (selects op k) sample.xs sample.after n
  | _, _ => false

private def comparison : Query.CountWhere.Op → String
  | .ne => "x ≠ k"
  | .eq => "x = k"
  | .lt => "x < k"
  | .le => "x ≤ k"
  | .gt => "k < x"
  | .ge => "k ≤ x"

private def opposite : Query.CountWhere.Op → Query.CountWhere.Op
  | .ne => .eq
  | .eq => .ne
  | .lt => .ge
  | .le => .gt
  | .gt => .le
  | .ge => .lt

def description : Transform → String
  | .reverse => "Reverse the entire slice in place and return void."
  | .sort012 => "Sort a slice of zeros, ones and twos in ascending order, preserving multiplicities. Return void."
  | .keyed op =>
    if compacts op then
      s!"Keep elements satisfying {comparison op} in input order. Return their count and preserve the original cells beyond the prefix."
    else
      s!"Return the split. Preserve the multiset, with {comparison op} before the split and {comparison (opposite op)} after it. No stability guarantee."

private def post : Transform → String
  | .reverse => "v = .unit ∧ a = xs.reverse"
  | .sort012 => "v = .unit ∧ a.Perm xs ∧ a.Pairwise (· ≤ ·)"
  | .keyed op => if compacts op then
      s!"∃ w : Nat, v = .num w ∧ w ≤ xs.length ∧
    a.take w = xs.filter (fun x => decide ({comparison op})) ∧
    Each a (fun j x => w ≤ j → x = cell xs j)"
    else
      s!"∃ r : Nat, v = .num r ∧ r ≤ xs.length ∧ a.Perm xs ∧
    Each a (fun j x => (j < r → {comparison op}) ∧ (r ≤ j → {comparison (opposite op)}))"

def domain : Transform → String
  | .sort012 => "xs.length ≤ 2147483647 ∧ Mutable.Elements xs (fun x => 0 ≤ x ∧ x ≤ 2)"
  | _ => "xs.length ≤ 2147483647"

private def statement (kind : Transform) (slots : Nat) (args : String) : String :=
  let header := "import Imported
import Theseus.Framework.MutableInfer

namespace App
open Theseus Framework Framework.Buffer Framework.Buffer.Mutable Logic

"
  let body := if !kind.isKeyed then
    let update := if kind == .sort012 then "arranged" else "List.reverse"
    let witness := if kind == .sort012 then "simp [allowed, Mutable.Elements]" else "unfold allowed; decide"
    s!"def allowed (xs : List Int) : Prop := {kind.domain}

def Claim (p : Program) : Prop :=
  Buffer.Contract p symbol allowed (fun _ => {slots}) {update}

theorem nonempty : allowed [1] := by {witness}"
  else
    s!"def allowed (xs : List Int) (_ : Int) : Prop := {kind.domain}

def layout : Scalar.Layout Int :=
  Scalar.layoutOf (cpp_select% (definition program symbol)) fun a n x => [{args}]

def objective : Mutable.Post := fun xs k a v =>
  {kind.post}

def Claim (p : Program) : Prop :=
  Mutable.Contract p symbol layout allowed {slots}
    (fun xs k a v => outside allCells xs k a ∧ objective xs k a v)

theorem nonempty : allowed [1] 2 := by unfold allowed; decide"
  let bridge := if kind == .sort012 then "import Theseus.Framework.MutableBridge\n" else ""
  bridge ++ header ++ body ++ "\n\nend App\n"

private def proof (kind : Transform) (symbol : String) : String :=
  let key := if !kind.isKeyed then "_" else "k"
  let conclude := match kind with
    | .reverse => "Mutable.Contract.determined Inferred.correct (fun _ _ => rfl)"
    | .sort012 => "Mutable.Contract.ordered Inferred.correct (fun _ _ => rfl)"
    | .keyed _ => "Inferred.correct"
  s!"import Spec
import Theseus.Framework.RegionDiscover
import Theseus.Framework.MutableBridge

namespace App
open Theseus Framework Framework.Buffer Framework.Buffer.Mutable Logic

namespace Inferred
cpp_discover_regions program {reprStr symbol}
  requires (fun xs _ => {kind.domain})
  modifies allCells
  ensures (fun xs {key} a v => {kind.post})
end Inferred

theorem result : Claim program :=
  {conclude}

end App
"

def prepare (kind : Transform) (decl : Json) (fn : Func) : IO Query.Template := do
  let types := (rows decl "parameters").toList.map fun p => str p "type"
  let ordinary := (field decl "receiver").isNull
  if !kind.isKeyed then
    unless ordinary && str decl "result" == "void" && types == ["int *", "int"] do
      reject "unsupported" s!"{kind.name} requires a void function taking int* and int length in that order."
  else
    unless ordinary && str decl "result" == "int" && types.count "int" == 2 &&
        types.filter (· != "int") == ["int *"] do
      reject "unsupported" s!"{kind.name} requires an int return, one int* and two int parameters."
  let plan ← match Mutable.Flow.discover fn with
    | .ok plan => pure plan
    | .error why => reject "unsupported" s!"Cannot infer an in-place loop layout. {why}"
  let roles := plan.params.map fun id =>
    if id == plan.ptr then "data" else if id == plan.len then "length" else "key"
  let args := LoopSyntax.layoutArgs plan.params plan.ptr plan.len
  let report := obj [("name", js kind.name), ("family", js "transform"), ("profile", js "library"),
    ("roles", toJson roles), ("slots", toJson plan.slots), ("parameters", field decl "parameters"),
    ("domain", js kind.domain), ("objective", js kind.description)]
  return ⟨kind.statement plan.slots args, kind.proof (str decl "key"), report, [
    s!"Review {kind.name} for ({String.intercalate ", " roles}) with {plan.slots} private slots.",
    kind.description,
    "Require an allocated slice even at length zero. The function may write anywhere within it.",
    "Review Spec.lean and run lock and verify. This library proof does not support trust or query replay."]⟩

end Transform
end Theseus.Terminal
