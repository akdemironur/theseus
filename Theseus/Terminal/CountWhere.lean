import Lean.Data.Json

/-! A conjunction of comparisons on the current element. No user-supplied
    expression or operator text is spliced into the generated Lean. -/
namespace Theseus.Terminal.Query
open Lean (Json toJson)

inductive Scan where
  | count | find | sinceLast | lastEnd | longest | anyHit | allHit | leading | trailing
  deriving BEq, Inhabited

def positionScans : List Scan := [.count, .find, .sinceLast, .lastEnd, .longest]
def flagScans : List Scan := [.anyHit, .allHit]
def runScans : List Scan := [.leading, .trailing, .longest, .count]
def scans : List Scan := positionScans ++ flagScans ++ [.leading, .trailing]

def Scan.name : Scan → String
  | .count => "count-where"
  | .find => "find-where"
  | .sinceLast => "since-last-where"
  | .lastEnd => "last-end-where"
  | .leading => "prefix-where"
  | .trailing => "suffix-where"
  | .longest => "longest-run-where"
  | .anyHit => "any-where"
  | .allHit => "all-where"

/-- Prefix and suffix scans stop at the first failure in the forward
    or reversed input. Within a class, the singleton probes suffice
    to establish agreement on signed inputs. See FilterCoverage. -/
def Scan.comparisonClass : Scan → Scan
  | .leading => .find
  | .trailing => .sinceLast
  | mode => mode

def Scan.flag (s : Scan) := "--" ++ s.name

namespace CountWhere

inductive Op where
  | eq | ne | lt | le | gt | ge
  deriving BEq, Inhabited

inductive Operand where
  | key
  | literal (value : Int)
  deriving BEq, Inhabited

structure Clause where
  op : Op
  rhs : Operand
  deriving BEq, Inhabited

private def Op.spelling : Op → String × String
  | .eq => ("==", "=")
  | .ne => ("!=", "≠")
  | .lt => ("<", "<")
  | .le => ("<=", "≤")
  | .gt => (">", ">")
  | .ge => (">=", "≥")

private def clause (row : Json) : Except String Clause := do
  let .arr #[.str name, value] := row | throw "Expected [operator, operand] for each comparison"
  let ops : List Op := [.eq, .ne, .lt, .le, .gt, .ge]
  let some op := ops.find? (fun o => o.spelling.1 == name)
    | throw "Use ==, !=, <, <=, > or >= as the operator"
  if value == .str "key" then return ⟨op, .key⟩
  let .ok n := value.getInt? | throw "Use \"key\" or a signed 32-bit integer as the operand"
  unless -2147483648 ≤ n && n ≤ 2147483647 do throw "Operand outside signed 32-bit range"
  return ⟨op, .literal n⟩

def parse (s : String) : Except String (List Clause) := do
  let .arr rows ← Json.parse s | throw "Expected a JSON array of comparisons"
  unless 1 ≤ rows.size && rows.size ≤ 4 do throw "Supply 1 to 4 comparisons"
  let clauses ← rows.toList.mapM clause
  unless clauses.eraseDups == clauses do throw "Comparisons must be distinct"
  return clauses

def encode (clauses : List Clause) : String :=
  (Json.arr (clauses.toArray.map fun c =>
    let value := match c.rhs with
      | .key => Json.str "key"
      | .literal n => toJson n
    Json.arr #[.str c.op.spelling.1, value])).compress

private def predicate (clauses : List Clause) : String :=
  let terms := clauses.map fun c =>
    let rhs := match c.rhs with
      | .key => "key"
      | .literal n => s!"({n} : Int)"
    s!"x {c.op.spelling.2} {rhs}"
  if terms.isEmpty then "True" else String.intercalate " ∧ " terms

def sumStep (clauses : List Clause) : String :=
  s!"(fun acc x => if {predicate clauses} then acc + x else acc)"

def objective (clauses : List Clause) (scan : Scan := .count) : String :=
  let pred := predicate clauses
  let hit := s!"(fun x => decide ({pred}))"
  match scan with
  | .anyHit => "(xs.any " ++ hit ++ ").toNat"
  | .allHit => "(xs.all " ++ hit ++ ").toNat"
  | .count => "xs.countP " ++ hit
  | .find => "xs.findIdx " ++ hit
  | .sinceLast => "xs.reverse.findIdx " ++ hit
  | .lastEnd => "xs.length - xs.reverse.findIdx " ++ hit
  | .leading => s!"xs.findIdx (fun x => decide (¬ ({pred})))"
  | .trailing => s!"xs.reverse.findIdx (fun x => decide (¬ ({pred})))"
  | .longest =>
    s!"((List.range (xs.length + 1)).map fun i => (xs.take i).reverse.findIdx (fun x => !(decide ({pred})))).foldl max 0"

private def Clause.bound (c : Clause) (key : Int) : Int :=
  match c.rhs with
  | .key => key
  | .literal n => n

private def Clause.holds (c : Clause) (x key : Int) : Bool :=
  let y := c.bound key
  match c.op with
  | .eq => x == y
  | .ne => x != y
  | .lt => x < y
  | .le => x ≤ y
  | .gt => x > y
  | .ge => x ≥ y

def «matches» (cs : List Clause) (x key : Int) : Bool := cs.all (·.holds x key)

/-- Compare each reading with its predecessor, using the scalar argument
    for the predecessor of the first reading. -/
def transitions (op : Op) (xs : List Int) (key : Int) : Nat :=
  ((key :: xs).zip xs).countP fun pair => «matches» [⟨op,.key⟩] pair.2 pair.1

def transitionObjective (op : Op) : String :=
  s!"((key :: xs).zip xs).countP (fun pair => decide (pair.2 {op.spelling.2} pair.1))"

private def transitionKind : Op → String
  | .gt => "rises"
  | .lt => "falls"
  | .eq => "repeats"
  | .ne => "changes"
  | .ge => "nondecreasing"
  | .le => "nonincreasing"

def transitionName (op : Op) := "count-" ++ transitionKind op
def pairCountName (op : Op) := "pair-" ++ transitionKind op

/-- Count only transitions with both readings in this slice. -/
def pairCount (op : Op) (xs : List Int) : Nat :=
  (xs.zip xs.tail).countP fun pair => «matches» [⟨op,.key⟩] pair.2 pair.1

def pairCountObjective (op : Op) : String :=
  s!"(xs.zip xs.tail).countP (fun pair => decide (pair.2 {op.spelling.2} pair.1))"

def pairRunName : Op → String
  | .gt => "longest-increasing"
  | .lt => "longest-decreasing"
  | .eq => "longest-constant"
  | .ne => "longest-changing"
  | .ge => "longest-nondecreasing"
  | .le => "longest-nonincreasing"

/-- A run of n matching pairs spans n + 1 elements. Only the empty
    slice has no singleton from which to start a run. -/
def pairRun (op : Op) (xs : List Int) : Nat :=
  if xs.isEmpty then 0 else
    let pairs := xs.zip xs.tail
    ((List.range (pairs.length + 1)).map fun i =>
      (pairs.take i).reverse.findIdx (fun pair => !(«matches» [⟨op,.key⟩] pair.2 pair.1))).foldl max 0 + 1

/-- Locate the leftmost interval of a given length. Callers supply the
    maximal length computed by the independent prefix specification. -/
def firstWindow (op : Op) (xs : List Int) (n : Nat) : Nat :=
  (List.range (xs.length + 1 - n)).findIdx fun i =>
    let ys := (xs.drop i).take n
    (ys.zip ys.tail).all fun pair => «matches» [⟨op,.key⟩] pair.2 pair.1

def pairRunObjective (op : Op) : String :=
  "if xs.isEmpty then 0 else ((List.range ((xs.zip xs.tail).length + 1)).map fun i => " ++
    s!"((xs.zip xs.tail).take i).reverse.findIdx (fun pair => !(decide (pair.2 {op.spelling.2} pair.1)))).foldl max 0 + 1"

def pairRunProof (op : Op) : String := s!"
theorem Audit.contiguous (xs : List Int) (key : Int) (n : Nat) :
    n ≤ objective xs key ↔
      ∃ ys, List.IsInfix ys xs ∧ ys.length = n ∧ ∀ pair ∈ ys.zip ys.tail, pair.2 {op.spelling.2} pair.1 := by
  change n ≤ longestPairRun xs (fun pair => decide (pair.2 {op.spelling.2} pair.1)) ↔ _
  rw [longestPairRun_spec]
  simp only [decide_eq_true_eq]

def Audit.window (xs : List Int) (n start : Nat) : Bool :=
  let ys := (xs.drop start).take n
  decide (start + n ≤ xs.length) &&
    (ys.zip ys.tail).all fun pair => decide (pair.2 {op.spelling.2} pair.1)
"

/-- The left endpoint is the pair index. A miss returns the original
    length, including the empty and singleton cases. -/
def adjacent (op : Op) (right : Bool) (xs : List Int) : Nat :=
  let pairs := xs.zip xs.tail
  let j := pairs.findIdx fun pair => (Clause.mk op .key).holds pair.1 pair.2
  if j < pairs.length then (if right then j + 1 else j) else xs.length

def adjacentObjective (op : Op) (right : Bool) : String :=
  let hit := if right then "j + 1" else "j"
  s!"let j := (xs.zip xs.tail).findIdx (fun pair => decide (pair.1 {op.spelling.2} pair.2)); " ++
    s!"if j < (xs.zip xs.tail).length then {hit} else xs.length"

def adjacentName (op : Op) (right : Bool) : String :=
  match op with
  | .eq => if right then "first-repeat" else "adjacent-equal"
  | .ne => if right then "first-change" else "adjacent-different"
  | .lt => if right then "descending-until" else "adjacent-rise"
  | .gt => if right then "sorted-until" else "adjacent-fall"
  | .le => if right then "strictly-descending-until" else "adjacent-nondecrease"
  | .ge => if right then "strictly-sorted-until" else "adjacent-nonincrease"

/-- With no adjacent pair, every universal check succeeds and every
    existential check fails. The result is an integer flag. -/
def orderFlag (op : Op) (every : Bool) (xs : List Int) : Nat :=
  let pairs := xs.zip xs.tail
  let test := fun (pair : Int × Int) => (Clause.mk op .key).holds pair.1 pair.2
  (if every then pairs.all test else pairs.any test).toNat

def orderObjective (op : Op) (every : Bool) : String :=
  let quantifier := if every then "all" else "any"
  s!"((xs.zip xs.tail).{quantifier} (fun pair => decide (pair.1 {op.spelling.2} pair.2))).toNat"

/-- Exchange a required relation with its first violation. -/
def Op.complement : Op → Op
  | .eq => .ne
  | .ne => .eq
  | .lt => .ge
  | .ge => .lt
  | .le => .gt
  | .gt => .le

private def Op.transitivity? : Op → Option String
  | .lt => some "Int.lt_trans"
  | .le => some "Int.le_trans"
  | .gt => some "(fun h k => Int.lt_trans k h)"
  | .ge => some "(fun h k => Int.le_trans k h)"
  | .eq => some "Eq.trans"
  | .ne => none

/-- Exhibit the global relation proved by a successful local ordering
    check. Inequality is deliberately excluded as it is not transitive. -/
def pairwiseProof (op : Op) : String := Id.run do
  let some trans := op.transitivity? | return ""
  let rel := s!"(· {op.spelling.2} ·)"
  return s!"
theorem Audit.pairwise (xs : List Int) (key : Int) :
    objective xs key = (decide (xs.Pairwise {rel})).toNat :=
  adjacentAllPairwise (α := Int) {rel} {trans} xs

theorem Audit.checkOrder (xs : List Int) (key : Int) (valid : allowed xs key) :
    ReturnsOn xs key (decide (xs.Pairwise {rel})).toNat := by
  rw [← Audit.pairwise xs key]
  exact Audit.allCalls xs key valid
"

/-- For a flag, recover the same first violation as the corresponding
    endpoint search. Both forms prove the exact maximal prefix. -/
def prefixProof (op : Op) (flag : Bool) : String := Id.run do
  let some trans := op.transitivity? | return ""
  let rel := s!"(· {op.spelling.2} ·)"
  let test := s!"(fun pair => decide (pair.1 {op.complement.spelling.2} pair.2))"
  let index := if flag then adjacentObjective op.complement true else "objective xs 0"
  let link := if flag then s!"
theorem Audit.accepted (xs : List Int) (key : Int) :
    objective xs key = 1 ↔ Audit.prefixLength xs = xs.length := by
  rw [Audit.pairwise, ← Audit.whole]
  by_cases ok : xs.Pairwise {rel} <;> simp [ok]
" else ""
  return s!"
def Audit.prefixLength (xs : List Int) : Nat := {index}

theorem Audit.sortedPrefix (xs : List Int) :
    let i := Audit.prefixLength xs
    i ≤ xs.length ∧ (∀ k, k ≤ xs.length → ((xs.take k).Pairwise {rel} ↔ k ≤ i)) ∧
      (∀ h : i < xs.length, 0 < i ∧ ¬ (xs[i - 1] {op.spelling.2} xs[i])) :=
  Theseus.Framework.Buffer.Scalar.sortedPrefix (α := Int) {rel} {trans} {test} (by intro x y; simp only [decide_eq_true_eq] <;> omega) xs

theorem Audit.whole (xs : List Int) :
    xs.Pairwise {rel} ↔ Audit.prefixLength xs = xs.length := by
  have full := (Audit.sortedPrefix xs).2.1 xs.length (Nat.le_refl _)
  rw [List.take_length] at full
  have bound := (Audit.sortedPrefix xs).1
  exact full.trans ⟨fun h => Nat.le_antisymm bound h, fun h => by omega⟩
" ++ link

def orderName (op : Op) (every : Bool) : String :=
  match op with
  | .eq => if every then "is-constant" else "has-repeat"
  | .ne => if every then "no-adjacent-equal" else "has-change"
  | .lt => if every then "is-strictly-sorted" else "has-rise"
  | .gt => if every then "is-strictly-descending" else "has-fall"
  | .le => if every then "is-sorted" else "has-nondecrease"
  | .ge => if every then "is-descending" else "has-nonincrease"

def count (clauses : List Clause) (xs : List Int) (key : Int) : Nat :=
  xs.countP fun x => clauses.all (·.holds x key)

def answer (scan : Scan) (clauses : List Clause) (xs : List Int) (key : Int) : Nat :=
  let hit := fun x => clauses.all (·.holds x key)
  match scan with
  | .anyHit => (xs.any hit).toNat
  | .allHit => (xs.all hit).toNat
  | .count => count clauses xs key
  | .find => xs.findIdx hit
  | .sinceLast => xs.reverse.findIdx hit
  | .lastEnd => xs.length - xs.reverse.findIdx hit
  | .leading => xs.findIdx fun x => !(hit x)
  | .trailing => xs.reverse.findIdx fun x => !(hit x)
  | .longest =>
    ((List.range (xs.length + 1)).map fun i =>
      (xs.take i).reverse.findIdx (fun x => !(hit x))).foldl max 0

/-- The signed search convention reserves −1 for exhaustion. -/
def indexAnswer (cs : List Clause) (xs : List Int) (key : Int) : Int :=
  let i := answer .find cs xs key
  if i < xs.length then (i : Int) else -1

/-- Subtract after converting to Int, so the empty prefix gives −1. -/
def lastIndexAnswer (cs : List Clause) (xs : List Int) (key : Int) : Int :=
  (answer .lastEnd cs xs key : Int) - 1

inductive IndexKind where
  | first | last
  deriving BEq

def IndexKind.answer : IndexKind → List Clause → List Int → Int → Int
  | .first => indexAnswer
  | .last => lastIndexAnswer

private def inRange (n : Int) : Bool := -2147483648 ≤ n && n ≤ 2147483647

/-- Validate skipped inputs too. Each partial sum must fit before proceeding. -/
def sumAnswer? (cs : List Clause) (xs : List Int) (key : Int) : Option Int := do
  guard (xs.length ≤ 2147483647 && (key :: xs).all inRange)
  let mut acc : Int := 0
  for x in xs do
    if «matches» cs x key then
      acc := acc + x
      guard (inRange acc)
  return acc

/-- A small, explicit vocabulary. The implementation cannot supply
    constants or choose the desired predicate. -/
def literals (text : String) : Except String (List Int) := do
  let .ok xs := Json.parse text >>= Lean.fromJson? (α := List Int)
    | throw "Use a JSON array of signed integer literals"
  unless xs.length ≤ 4 && xs.Nodup && xs.all inRange do
    throw "Supply at most four distinct signed 32-bit integer literals"
  return xs

/-- One or two comparisons, never repeating a clause or permuting a pair.
    Keep syntactically different filters separate even if they agree on the
    sampled inputs. Five operands give at most 30 + 435 possibilities. -/
def hypotheses (values : List Int) : List (List Clause) :=
  let operands := values.map Operand.literal ++ [.key]
  let ops : List Op := [.eq, .ne, .lt, .le, .gt, .ge]
  let terms := operands.flatMap fun rhs => ops.map fun op => Clause.mk op rhs
  terms.map (fun c => [c]) ++ terms.zipIdx.flatMap fun (a,i) =>
    (terms.drop (i+1)).map fun b => [a,b]

/-- Small values first. Include both sides of literal and key boundaries
    without crossing the signed 32-bit endpoints. -/
def probes (clauses : List Clause) : List (Int × Int) :=
  let near := clauses.flatMap fun c => match c.rhs with
    | .key => []
    | .literal n => [n, n-1, n+1]
  let values := ([0, -1, 1] ++ near ++ [-2147483648, 2147483647]).filter inRange
  values.eraseDups.flatMap fun x =>
    (([0, x, x-1, x+1].filter inRange).eraseDups).map fun k => (x,k)

/-- One hit and one miss at a common key expose order dependence.
    Try both orders, since a sorted contract can exclude one of them. -/
def orderProbes (scan : Scan) (clauses : List Clause) : List (List Int × Int) := Id.run do
  if scan == .count then return []
  let pairs := probes clauses
  let values := (pairs.map Prod.fst).eraseDups
  let mut result := []
  for k in (pairs.map Prod.snd).eraseDups do
    let xs := ([k, k-1, k+1].filter inRange) ++ values
    let hit := fun x => clauses.all (·.holds x k)
    let some x := xs.find? hit | continue
    let some y := xs.find? (!hit ·) | continue
    result := ([x,y],k) :: ([y,x],k) :: result
    -- A run length and a count first disagree on two hits separated by a miss.
    if scan == .longest then result := ([x,y,x],k) :: result
  return result.reverse

/-- Two copies of a matching value separate first from last even
    for filters that cannot select two distinct values. -/
def repeatedHits (clauses : List Clause) : List (List Int × Int) :=
  (probes clauses).filterMap fun (x,k) =>
    if «matches» clauses x k then some ([x,x],k) else none

/-- Try nonzero hits, misses and repetitions up to the example length
    limit. An overflowing repetition also tests a contract exclusion. -/
def sumProbes (cs : List Clause) : List (List Int × Int) :=
  let pairs := probes cs
  let hits := pairs.filter fun (x,k) => x != 0 && «matches» cs x k
  let missed := pairs.find? fun (x,k) => x != 0 && !«matches» cs x k
  let singles := [hits.find? (·.1 < 0), hits.find? (·.1 > 0), missed]
  let repeated := hits.map fun (x,k) => ([x,x],k)
  let safe := repeated.find? fun (xs,k) => (sumAnswer? cs xs k).isSome
  let overflow := hits.filterMap fun (x,k) => do
    let limit : Nat := if x < 0 then 2147483648 else 2147483647
    let n := limit / x.natAbs + 1
    guard (n ≤ 16)
    return (x, (List.replicate n x,k))
  let extremes := [overflow.find? (·.1 < 0), overflow.find? (·.1 > 0)]
  let initial : List (List Int × Int) := [([],0), ([-1],0)]
  let selected := singles.filterMap fun p => p.map fun (x,k) => ([x],k)
  (initial ++ selected ++ safe.toList ++ extremes.filterMap (·.map Prod.snd)).eraseDups

/-- Suggest inputs for independent review. A missing witness describes
    only this search and never certifies that a comparison is redundant. -/
def review (clauses : List Clause) (scan : Scan := .count) (sumWhere : Bool := false)
    (indexWhere : Option IndexKind := none) : Json :=
  let pairs := probes clauses
  -- A zero hit leaves a sum unchanged. Prefer a visible contribution.
  let candidates := if sumWhere then pairs.filter (·.1 != 0) ++ pairs.filter (·.1 == 0) else pairs
  let accepted := candidates.find? fun (x,k) => «matches» clauses x k
  let checks := clauses.zipIdx.map fun (c,i) =>
    let others := clauses.eraseIdx i
    let eligible := candidates.filter fun (x,k) => «matches» others x k
    let isolated := eligible.find? fun (x,k) => !c.holds x k
    let boundary := eligible.find? fun (x,k) => x == c.bound k
    (isolated, boundary)
  let selected := (accepted.toList ++ checks.flatMap fun (a,b) => a.toList ++ b.toList).eraseDups
  let index := fun (p : Option (Int × Int)) => toJson (p.map selected.idxOf)
  let details := checks.zipIdx.map fun ((a,b), i) =>
    Json.mkObj [("index",toJson i), ("isolatedFailure",index a), ("boundary",index b)]
  let singles := selected.map fun (x,k) => ([x],k)
  let extra := if sumWhere then sumProbes clauses else if scan == .count then [] else
    [([],0)] ++ (orderProbes scan clauses).take (if scan == .longest then 3 else 2) ++
      accepted.toList.map (fun (x,k) => ([x,x],k))
  let inputs := if sumWhere then (singles ++ extra).eraseDups else singles ++ extra
  let rows := inputs.map fun (xs,k) =>
    let expected := if sumWhere then toJson (sumAnswer? clauses xs k)
      else if let some kind := indexWhere then toJson (kind.answer clauses xs k)
      else toJson (answer scan clauses xs k)
    Json.mkObj [("xs",toJson xs), ("key",toJson k), ("expected",expected)]
  Json.mkObj [("suggestedExamples",toJson rows),
    ("coverage",Json.mkObj [("probed",toJson pairs.length), ("accepted",index accepted),
      ("clauses",toJson details)])]

/-- Agreement on these singletons implies agreement of every partial
    sum on signed inputs. See sum_no_mismatch_iff in FilterCoverage. -/
def sameSum (a b : List Clause) : Bool :=
  ((probes (a ++ b)).find? fun (x,k) => sumAnswer? a [x] k != sumAnswer? b [x] k).isNone

end CountWhere
end Theseus.Terminal.Query
