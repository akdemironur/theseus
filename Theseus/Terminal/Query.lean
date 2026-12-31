import Theseus.Framework.ScalarFlow
import Theseus.Terminal.Core
import Theseus.Terminal.QueryBridge
import Theseus.Terminal.CountWhere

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

/-- The default interview still distinguishes the eight named queries.
    Filtered scans require an explicit choice at generation time. -/
inductive Operation where
  | named (kind : Kind)
  | filtered (scan : Scan) (clauses : List CountWhere.Clause)

def Operation.countWhere := Operation.filtered .count

def Operation.name : Operation → String
  | .named k => k.name
  | .filtered scan _ => scan.name

def Operation.objective : Operation → String
  | .named k => k.objective
  | .filtered scan clauses => CountWhere.objective clauses scan

def Operation.clauses : Operation → List CountWhere.Clause
  | .named _ => []
  | .filtered _ cs => cs

def Operation.orderProbes : Operation → List (List Int × Int)
  | .filtered scan cs => if scan == .count then [] else CountWhere.orderProbes cs
  | .named _ => []

structure Intent where
  op : Operation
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

def Operation.domain (op : Operation) : String :=
  let ordered := match op with
    | .named k => k.sorted
    | .filtered .. => false
  "xs.length ≤ 2147483647" ++ if ordered then " ∧ xs.Pairwise (· ≤ ·)" else ""

private def marker (scan : Scan) := "-- Theseus " ++ scan.name ++ " "

private def header (op : Operation) : String :=
  let (metadata, binder) := match op with
    | .named _ => ("", "key")
    | .filtered scan clauses =>
      (marker scan ++ CountWhere.encode clauses ++ "\n",
        if clauses.any (fun c => c.rhs == CountWhere.Operand.key) then "key" else "_")
  metadata ++ s!"import Imported
import Theseus.Behavior

namespace App
open Theseus

def allowed (xs : List Int) (_ : Int) : Prop := {op.domain}
def objective (xs : List Int) ({binder} : Int) : Nat := {op.objective}

theorem nonempty : allowed [1] 2 := by unfold allowed; decide
"

/-- Render a query for a checked layout. The caller supplies the three Lean
    argument expressions in declaration order, separated by comma and space. -/
def renderSpec (intent : Intent) (slots : Nat) (values : String) : String :=
  header intent.op ++ String.join (intent.samples.zipIdx.map fun (row,i) => row.lemmaText i) ++
    QueryBridge.spec slots values ++ "\nend App\n"

private def renderProof (intent : Intent) (slots : Nat) (values : List String) : String :=
  let args := LoopSyntax.layoutArgs values ".ptr a" ".num xs.length"
  s!"import Spec
import Theseus.Framework.ScalarInfer
import Theseus.Framework.ScalarWitness
import Theseus.Logic.SegmentSound

namespace App
open Theseus Framework Framework.Buffer.Scalar Logic

def selected := cpp_select% (definition program symbol)
def layout : Layout Int := layoutOf selected fun a n x => [{args}]
abbrev spec := Contract program symbol layout allowed (fun _ => {slots}) (fun xs k => objective xs k)

cpp_readonly_plan selected
cpp_readonly_prove selected
" ++ QueryBridge.proof ++ String.join (intent.samples.zipIdx.map fun (row,i) => row.callText i) ++
    "\nend App\n"

-- Recover only literal arguments. The final round trip checks the theorem
-- names, both occurrences of the arguments and the entire proof text.
private def readLemma (line : String) : Option Sample := do
  guard (line.length ≤ 600)
  let (list, arg, expected) ← match line.splitOn " " with
    | _ :: _ :: _ :: "allowed" :: xs :: k :: "∧" :: "objective" :: _ :: _ :: "=" :: n :: _ =>
      pure (xs, k, some (← n.toNat?))
    | _ :: _ :: _ :: "¬" :: "allowed" :: xs :: k :: _ => pure (xs, k, none)
    | _ => none
  let items ← (← list.dropPrefix? "[").dropSuffix? "]"
  let xs ← if items.isEmpty then pure [] else (items.toString.splitOn ",").mapM String.toInt?
  let key ← (← (← arg.dropPrefix? "(").dropSuffix? ")").toString.toInt?
  guard (xs.length ≤ 16 && (key :: xs).all (fun n => -2147483648 ≤ n && n ≤ 2147483647))
  return ⟨xs, key, expected⟩

private def reconstruct (source : String) : Option (Intent × Nat × List String) := do
  let op ← if let some scan := scans.find? (fun s => source.startsWith (marker s)) then do
      let marked ← source.dropPrefix? (marker scan)
      let data := (marked.toString.splitOn "\n").headD ""
      pure (Operation.filtered scan (← (CountWhere.parse data).toOption))
    else Operation.named <$> kinds.find? (fun k => source.startsWith (header (.named k)))
  let tail ← source.dropPrefix? (header op)
  let [examples, body] := tail.toString.splitOn "\ndef privateSlots : Nat := " | none
  let digits :: _ :: arguments :: _ := body.splitOn "\n" | none
  guard (digits.length ≤ 10)
  let slots ← digits.toNat?
  guard (4 ≤ slots && slots ≤ 2^31 - 2)
  let [_, operands] := arguments.splitOn " := [" | none
  let values := (← operands.dropSuffix? "]").toString.splitOn ", "
  guard (values.length == 3 && [".ptr a", ".num xs.length", ".num key"].all values.contains)
  let lines := (examples.splitOn "\n").dropLast
  guard (lines.length ≤ 32)
  let samples ← lines.mapM readLemma
  let intent : Intent := ⟨op, samples⟩
  guard (renderSpec intent slots (String.intercalate ", " values) == source)
  return (intent, slots, values)

/-- Refuse arbitrary Lean prefixes. A custom objective can read App.program,
    so unchanged source alone need not preserve its meaning after an edit. -/
def generatedSpec (source : String) : Bool :=
  (reconstruct source).isSome

structure Reviewed where
  proof : String
  op : Operation
  samples : List Sample
  arguments : List String
  slots : Nat

def Reviewed.roles (query : Reviewed) : List String :=
  query.arguments.map fun a =>
    if a == ".ptr a" then "data" else if a == ".num key" then "key" else "length"

/-- Recover the positive proof from the reviewed specification alone. A changed
    body must satisfy the original argument order, examples and slot budget. -/
def reviewed? (source : String) : Option Reviewed := do
  let (intent, slots, values) ← reconstruct source
  return ⟨renderProof intent slots values, intent.op, intent.samples, values, slots⟩

def generatedProof? (source : String) : Option String :=
  (reviewed? source).map (·.proof)

/-- A test predicate for the application's own test runner. Only fixed C++
    tokens and integer literals are emitted. Supply the function at the call
    site so no symbol spelling, linkage or header location has to be guessed. -/
def Reviewed.regression (query : Reviewed) (xs : List Int) (key : Int) (expected : Nat) : String :=
  let types := query.arguments.map fun arg => if arg == ".ptr a" then "const int*" else "int"
  let actuals := query.arguments.map fun arg =>
    if arg == ".ptr a" then "xs" else if arg == ".num xs.length" then toString xs.length else toString key
  -- As in Witness.caller, the empty slice has a valid base and length zero.
  let data := if xs.isEmpty then "0" else String.intercalate ", " (xs.map toString)
  "inline bool theseus_regression(int (*query)(" ++ String.intercalate ", " types ++ ")) {\n" ++
  "    const int xs[] = {" ++ data ++ "};\n" ++
  "    return query(" ++ String.intercalate ", " actuals ++ ") == " ++ toString expected ++ ";\n}\n"

def checkSignature (decl : Json) : IO Unit := do
  let types := (rows decl "parameters").toList.map fun p => str p "type"
  unless (field decl "receiver").isNull && str decl "result" == "int" &&
      types.count "int" == 2 && (types.filter (· != "int")) == ["const int *"] do
    reject "unsupported" "Query contracts require an int return, one const int* and two int parameters."

def prepare (intent : Intent) (decl : Json) (fn : Func) : IO Template := do
  let kind := intent.op
  checkSignature decl
  let plan ← match Scalar.Flow.infer fn with
    | .ok plan => pure plan
    | .error why => reject "unsupported" s!"Cannot infer a read-only query layout. {why}"
  unless (plan.locals.lookup plan.lo).isSome && (plan.locals.lookup plan.result).isSome do
    reject "unsupported" "The read-only planner needs a local induction variable and a returned local."
  let roles := plan.params.map fun id =>
    if id == plan.ptr then "data" else if id == plan.len then "length" else "key"
  let values := plan.params.map fun id =>
    if id == plan.ptr then ".ptr a" else if id == plan.len then ".num xs.length" else ".num key"
  let domain := kind.domain
  let spec := renderSpec intent plan.slots (String.intercalate ", " values)
  let proof := renderProof intent plan.slots values
  let report := obj [("name", js kind.name), ("roles", toJson roles), ("slots", toJson plan.slots),
    ("parameters", field decl "parameters"), ("domain", js domain), ("objective", js kind.objective),
    ("examples", toJson intent.samples.length)]
  return ⟨spec, proof, report, [
    s!"Review {kind.name} for ({String.intercalate ", " roles}) with {plan.slots} private slots.",
    s!"Require {domain}. Return {kind.objective} and preserve caller blocks.",
    "Review Spec.lean before locking. Generation has not checked the proof."]⟩

end Theseus.Terminal.Query
