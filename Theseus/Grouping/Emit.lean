import Theseus.Traversal
import Theseus.Grouping.Certificate
import Theseus.Grouping.Orders
import Theseus.Repairability.Request

/-! Discover a sharp grouping limit from a two-argument C++ numerator.
    Search only proposes the limit, a positive example and an expression.
    The proof checks each one with the actual translation. -/
namespace Theseus.Grouping
open Lean (Json toJson fromJson?)
open Repairability (field fields str obj)

private def wrap (x : Int) := x % 4294967296

private structure Formula where
  source : String
  eval : Numerator

/-- Prediction for a small unsigned expression fragment. The generated
    symbolic execution must validate the prediction on arbitrary operands. -/
private def term (a b : String) : Nat → Expr → Option Formula
  | 0,_ => none
  | _+1, .lit i n => do
    guard (i.ty == .uint || i.ty == .int)
    return ⟨s!"({n} : Int)",fun _ _ => n⟩
  | _+1, .var _ id =>
    if id == a then some ⟨"(Int.ofNat x)", fun x _ => x⟩
    else if id == b then some ⟨"(Int.ofNat y)", fun _ y => y⟩
    else none
  | n+1, .cast i kind e => do
    guard (i.ty == .uint)
    let t ← term a b n e
    match kind with
    | "LValueToRValue" | "NoOp" => return t
    | "IntegralCast" => return ⟨"wrap (" ++ t.source ++ ")",fun x y => wrap (t.eval x y)⟩
    | _ => none
  | n+1, .binary i op l r => do
    guard (i.ty == .uint)
    let bin : Int → Int → Int ← match op with
      | "+" => some (· + ·)
      | "-" => some (· - ·)
      | "*" => some (· * ·)
      | _ => none
    let u ← term a b n l
    let v ← term a b n r
    return ⟨"wrap (" ++ u.source ++ " " ++ op ++ " " ++ v.source ++ ")",
      fun x y => wrap (bin (u.eval x y) (v.eval x y))⟩
  | _,_ => none

private def extract (p : Program) (name : String) : Option Formula := do
  let [f] := p.funcs.filter (·.name == name) | none
  let [a,b] := f.params | none
  guard (!a.isRef && !b.isRef && a.ty == .uint && b.ty == .uint && f.result == .uint)
  let .block [.ret (some e)] := f.body | none
  term a.id b.id 96 e

private def publicModel :=
  (((include_str "Model.lean").splitOn "namespace Theseus.Grouping\n").getD 1 "").splitOn
    "end Theseus.Grouping" |>.headD ""

private def spec (d seed n : Nat) :=
  "import Imported\nimport Theseus.Behavior\n\nnamespace App\nopen Theseus\n" ++ publicModel ++
  "\ndef Claim (p : Program) : Prop :=\n" ++
  "  (∀ a b : Nat, ∃ z : Int, Behavior.MustReach p (call symbol a b) (.final (.normal z))" ++
  " (fun s t => RollbackTrace.observe s t = [])) ∧\n" ++
  s!"  Possible p symbol {d} {seed} {n} ∧ ¬ Possible p symbol {d} {seed} {n+1} ∧\n  ¬ HasAssociative p symbol {d}\nend App\n"

private def proof (source : String) (arity depth count d seed n : Nat) (xs : List Nat) :=
  "import Spec\nimport Theseus.Grouping.Certificate\nimport Theseus.Grouping.Orders\n" ++
  "import Theseus.KernelEq\n\nnamespace App\nopen Theseus\n" ++
  "set_option maxRecDepth 30000\nset_option maxHeartbeats 300000000\n" ++
  "def wrap (x : Int) := x % 4294967296\ndef formula (x y : Nat) : Int := " ++ source ++ "\n" ++
  "theorem exactCall (x y : Nat) : Logic.To program (call symbol x y) " ++
  "(.final (.normal (formula x y))) := by\n" ++
  s!"  apply Interface.returnsOfLeaves {arity} {depth} {count}\n" ++
  "  run_tac Theseus.closeKernelEq `allOrders\n" ++
  s!"def witness : List Nat := {reprStr xs}\n" ++
  "theorem result : Claim program := by\n" ++
  "  refine ⟨fun a b => ⟨_, (exactCall a b).sound⟩, ?_⟩\n" ++
  "  have h : Grouping.Denotes program symbol formula := by\n" ++
  "    intro a b\n    have r := exactCall a b\n" ++
  "    exact ⟨Interface.reachesOfSegment r, fun z path => Outcome.normal.inj (Interface.onlyFinal path r)⟩\n" ++
  s!"  exact Grouping.sharp (d := {d}) (seed := {seed}) (n := {n}) (xs := witness) h\n" ++
  "    (by run_tac Theseus.closeKernelEq `construct)\n" ++
  "    (by run_tac Theseus.closeKernelEq `exclude)\nend App\n"

private def unknown (message : String) : Json :=
  obj [("status",.str "unknown"),("message",.str message)]

private def analyze (p : Program) (name : String) (query : Json) : Except String Json := do
  let r := field query "request"
  fields r ["scale","seed","limit"]
  let d : Nat ← fromJson? (field r "scale")
  let seed : Nat ← fromJson? (field r "seed")
  let limit : Nat ← fromJson? (field r "limit")
  let depth : Nat ← fromJson? (field query "depth")
  let nodes : Nat ← fromJson? (field query "nodes")
  let arity : Nat ← fromJson? (field query "arity")
  let names : List String ← fromJson? (field query "editable")
  unless names.isEmpty do throw "Grouping takes a fixed reference numerator. Omit --editable."
  unless 0 < d && d < 2^32 && seed ≤ d && limit ≥ 2 do
    throw "Use a positive uint scale, a seed in 0..scale and a limit of at least two."
  let some f := extract p name
    | return unknown "Expected a two-uint expression returning unsigned with +, - or *."
  -- Bound exploration before requesting the open-term certificate.
  let scan := traverse (successors p arity) nodes depth (call name seed seed)
  if !scan.complete || scan.outcomes.isEmpty then return unknown "Incomplete C++ expression exploration."
  let mut active := [[seed]]
  let mut widths := [1]
  let mut used := 0
  for k in [:limit-1] do
    let n := k+1
    used := used + active.length
    if used > nodes then return unknown "Grouping prefix budget exhausted."
    let next := active.flatMap fun xs => (nextValues f.eval d k xs).map fun v => xs ++ [v]
    if next.isEmpty then
      let some w := active.find? (checks f.eval d seed n)
        | return unknown "No single consistent table established for the preceding length."
      return obj [("status",.str "grouping_limit"), ("lastPossible",toJson n),
        ("firstImpossible",toJson (n+1)), ("seed",toJson seed), ("scale",toJson d),
        ("widths",toJson (widths.reverse ++ [0])), ("witness",toJson w),
        ("message",.str s!"One rounding rule works through {n} leaves. No rule works through {n+1}."),
        ("details",toJson [s!"Seed {seed}, scale {d}. Every binary grouping must agree at each length.",
          s!"One working sequence is {reprStr w}."]),
        ("spec",.str (spec d seed n)), ("proof",.str (proof f.source arity depth scan.outcomes.length d seed n w))]
    widths := next.length :: widths
    active := next
  return unknown "No sharp obstruction established within the requested length."

def emit (p : Program) (name : String) (query : Json) : Json :=
  match analyze p name query with
  | .ok j => j
  | .error msg => obj [("status",.str "invalid_input"),("message",.str msg)]

end Theseus.Grouping
