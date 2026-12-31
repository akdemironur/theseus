import Theseus.Framework.ScalarFlow
import Theseus.Terminal.Core
import Theseus.Terminal.QueryBridge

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

def parse (name : String) : IO Kind := do
  let some kind := kinds.find? (·.name == name)
    | reject "invalid_input" s!"Unknown contract {name}. Choose one of {String.intercalate ", " (kinds.map Kind.name)}."
  return kind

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
  expected : Option Nat

structure Intent where
  kind : Kind
  samples : List Sample := []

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
  return s!"
theorem Audit.call{i} : ReturnsOn {args} {n} := by
  rw [← Audit.sample{i}.2]
  exact Audit.allCalls _ _ Audit.sample{i}.1
"

structure Template where
  spec : String
  proof : String
  report : Json
  review : List String

def prepare (intent : Intent) (decl : Json) (fn : Func) : IO Template := do
  let kind := intent.kind
  let types := (rows decl "parameters").toList.map fun p => str p "type"
  unless (field decl "receiver").isNull && str decl "result" == "int" &&
      types.count "int" == 2 && (types.filter (· != "int")) == ["const int *"] do
    reject "unsupported" "Query contracts require an int return, one const int* and two int parameters."
  let plan ← match Scalar.Flow.infer fn with
    | .ok plan => pure plan
    | .error why => reject "unsupported" s!"Cannot infer a read-only query layout. {why}"
  unless (plan.locals.lookup plan.lo).isSome && (plan.locals.lookup plan.result).isSome do
    reject "unsupported" "The read-only planner needs a local induction variable and a returned local."
  let roles := plan.params.map fun id =>
    if id == plan.ptr then "data" else if id == plan.len then "length" else "key"
  let values := String.intercalate ", " <| plan.params.map fun id =>
    if id == plan.ptr then ".ptr a" else if id == plan.len then ".num xs.length" else ".num key"
  let args := LoopSyntax.layoutArgs plan.params plan.ptr plan.len
  let domain := "xs.length ≤ 2147483647" ++ if kind.sorted then " ∧ xs.Pairwise (· ≤ ·)" else ""
  let spec := s!"import Imported
import Theseus.Behavior

namespace App
open Theseus

def allowed (xs : List Int) (_ : Int) : Prop := {domain}
def objective (xs : List Int) (key : Int) : Nat := {kind.objective}

theorem nonempty : allowed [1] 2 := by unfold allowed; decide
" ++ String.join (intent.samples.zipIdx.map fun (row,i) => row.lemmaText i) ++
    QueryBridge.spec plan.slots values ++ "\nend App\n"
  let proof := s!"import Spec
import Theseus.Framework.ScalarInfer
import Theseus.Framework.ScalarWitness
import Theseus.Logic.SegmentSound

namespace App
open Theseus Framework Framework.Buffer.Scalar Logic

def selected := cpp_select% (definition program symbol)
def layout : Layout Int := layoutOf selected fun a n x => [{args}]
abbrev spec := Contract program symbol layout allowed (fun _ => {plan.slots}) (fun xs k => objective xs k)

cpp_readonly_plan selected
cpp_readonly_prove selected
" ++ QueryBridge.proof ++ String.join (intent.samples.zipIdx.map fun (row,i) => row.callText i) ++
    "\nend App\n"
  let report := obj [("name", js kind.name), ("roles", toJson roles), ("slots", toJson plan.slots),
    ("parameters", field decl "parameters"), ("domain", js domain), ("objective", js kind.objective),
    ("examples", toJson intent.samples.length)]
  return ⟨spec, proof, report, [
    s!"Review {kind.name} for ({String.intercalate ", " roles}) with {plan.slots} private slots.",
    s!"Require {domain}. Return {kind.objective} and preserve caller blocks.",
    "Review Spec.lean before locking. Generation has not checked the proof."]⟩

end Theseus.Terminal.Query
