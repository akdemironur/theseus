import Theseus.Framework.MutableFlow
import Theseus.Terminal.Query

/-! Mutable calls return ownership of the updated slice. Their postconditions
    and proof boundary are separate from the read-only query protocol. -/
namespace Theseus.Terminal
open Lean Framework.Buffer

inductive Transform where
  | reverse | removeKey | partitionLt
  deriving BEq

inductive Selection where
  | draft
  | query (intent : Query.Intent)
  | transform (kind : Transform)

namespace Transform

def name : Transform → String
  | .reverse => "reverse"
  | .removeKey => "remove-key"
  | .partitionLt => "partition-lt"

def parse (s : String) : IO Transform := do
  let choices : List Transform := [.reverse, .removeKey, .partitionLt]
  let some kind := choices.find? (·.name == s)
    | reject "invalid_input" s!"Use --transform with one of {String.intercalate ", " (choices.map name)}."
  return kind

private def description : Transform → String
  | .reverse => "Reverse the entire slice in place and return void."
  | .removeKey => "Return the number kept. Preserve the order of nonmatches in the prefix and the original cells beyond it."
  | .partitionLt => "Return the split. Preserve the multiset, with values below the key before the split and all others after it. No stability guarantee."

private def post : Transform → String
  | .reverse => "v = .unit ∧ a = xs.reverse"
  | .removeKey => "∃ w : Nat, v = .num w ∧ w ≤ xs.length ∧
    a.take w = xs.filter (fun x => decide (x ≠ k)) ∧
    Each a (fun j x => w ≤ j → x = cell xs j)"
  | .partitionLt => "∃ r : Nat, v = .num r ∧ r ≤ xs.length ∧ a.Perm xs ∧
    Each a (fun j x => (j < r → x < k) ∧ (r ≤ j → k ≤ x))"

private def domain := "xs.length ≤ 2147483647"

private def statement (kind : Transform) (slots : Nat) (args : String) : String :=
  let header := "import Imported
import Theseus.Framework.MutableInfer

namespace App
open Theseus Framework Framework.Buffer Framework.Buffer.Mutable Logic

"
  let body := if kind == .reverse then
    s!"def allowed (xs : List Int) : Prop := {domain}

def Claim (p : Program) : Prop :=
  Buffer.Contract p symbol allowed (fun _ => {slots}) List.reverse

theorem nonempty : allowed [1] := by unfold allowed; decide"
  else
    s!"def allowed (xs : List Int) (_ : Int) : Prop := {domain}

def layout : Scalar.Layout Int :=
  Scalar.layoutOf (cpp_select% (definition program symbol)) fun a n x => [{args}]

def objective : Mutable.Post := fun xs k a v =>
  {kind.post}

def Claim (p : Program) : Prop :=
  Mutable.Contract p symbol layout allowed {slots}
    (fun xs k a v => outside allCells xs k a ∧ objective xs k a v)

theorem nonempty : allowed [1] 2 := by unfold allowed; decide"
  header ++ body ++ "\n\nend App\n"

private def proof (kind : Transform) (symbol : String) : String :=
  let key := if kind == .reverse then "_" else "k"
  let conclude := if kind == .reverse then
      "Mutable.Contract.determined Inferred.correct (fun _ _ => rfl)"
    else "Inferred.correct"
  s!"import Spec
import Theseus.Framework.RegionDiscover
import Theseus.Framework.MutableBridge

namespace App
open Theseus Framework Framework.Buffer Framework.Buffer.Mutable Logic

namespace Inferred
cpp_discover_regions program {reprStr symbol}
  requires (fun xs _ => {domain})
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
  if kind == .reverse then
    unless ordinary && str decl "result" == "void" && types == ["int *", "int"] do
      reject "unsupported" "reverse requires a void function taking int* and int length in that order."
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
    ("domain", js domain), ("objective", js kind.description)]
  return ⟨kind.statement plan.slots args, kind.proof (str decl "key"), report, [
    s!"Review {kind.name} for ({String.intercalate ", " roles}) with {plan.slots} private slots.",
    kind.description,
    "Require an allocated slice even at length zero. The function may write anywhere within it.",
    "Review Spec.lean and run lock and verify. This library proof does not support trust or query replay."]⟩

end Transform
end Theseus.Terminal
