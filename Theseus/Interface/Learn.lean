import Theseus.Interface.Formula

/-! Learn small conjunctions of comparisons. Search works on columns of
truth values. Lean checks refutations directly on the original problem. -/
namespace Theseus.Induction.Learn
variable {X S : Type}

/-- Bit i describes row i. On exits the consequent is the postcondition
and is unaffected by any extra conjunct. -/
structure Signature where
  pre : Nat
  consequent : Nat
  deriving BEq, Hashable, Inhabited

def Signature.meet (a b : Signature) : Signature :=
  let pre := a.pre &&& b.pre
  ⟨pre, pre &&& a.consequent &&& b.consequent⟩

private def setBit (mask i : Nat) (v : Bool) :=
  if v then mask ||| (1 <<< i) else mask

private def Signature.add (a : Signature) (i : Nat) (pre post : Bool) : Signature :=
  ⟨setBit a.pre i pre, setBit a.consequent i post⟩

structure Table where
  base : Option Signature
  columns : Array (Atom × Signature)
  width : Nat
  eligible : Nat

private def readAll (ms : List (Measure X S)) (x : X) (s : S) : Array Nat :=
  (ms.map (·.read x s)).toArray

private def check (a : Atom) (v : Array Nat) := a.test v[a.left]! v[a.right]!

/-- Each (possibly costly) measurement runs once per selected endpoint,
independently of how many predicates mention it. -/
def tabulate (p : Problem X S) (base : Candidate X S) (ms : List (Measure X S))
    (samples : List (X × S)) : Table := Id.run do
  let atoms := (language ms.length).toArray
  let mut alive := Array.replicate atoms.size true
  let mut cols := Array.replicate atoms.size (default : Signature)
  let mut root : Signature := default
  let mut eligible := 0
  for (x,s) in samples, i in [:samples.length] do
    unless p.allowed x do continue
    eligible := eligible + 1
    unless base x (p.start x) do return ⟨none,#[],atoms.size,eligible⟩
    let running := p.guard x s
    let init := readAll ms x (p.start x)
    let now := readAll ms x s
    let after := if running then readAll ms x (p.next x s) else #[]
    let ok := if running then base x (p.next x s) else p.post x s
    root := root.add i (base x s) ok
    for a in atoms, j in [:atoms.size] do
      unless alive[j]! do continue
      unless check a init do
        alive := alive.set! j false
        continue
      cols := cols.modify j (·.add i (check a now) (!running || check a after))
  let mut seen : Std.HashSet Signature := {}
  let mut columns := #[]
  for a in atoms, j in [:atoms.size] do
    if alive[j]! then
      let profile := cols[j]!
      unless seen.contains profile do
        columns := columns.push (a,profile)
        seen := seen.insert profile
  return ⟨some (root.meet root), columns, atoms.size, eligible⟩

structure Result where
  status : String
  parts : List Atom := []
  explored : Nat := 0
  branches : Nat := 0

/-- A row admitted even by the strongest remaining conjunction must be
admitted by every sub-conjunction. Simultaneously remove all columns that
reject any of its required successors. At a failing fixed point no subset
can work. A separate, small certificate checks that claim. -/
def Table.reduce (t : Table) : Option Table := Id.run do
  let some base := t.base | return some t
  let mut cols := t.columns
  for _ in [:cols.size + 1] do
    let v := cols.foldl (fun acc col => acc.meet col.2) base
    let forced := v.pre ^^^ v.consequent
    if forced == 0 then return some {t with columns := cols}
    let keep := cols.filter fun col => (forced &&& col.2.consequent) == forced
    if keep.size == cols.size then return none
    cols := keep
  return none

/-- Every strengthening of a failing conjunction must reject the leaking
head. Adding conjuncts can never restore a rejected successor. Explore just
those children, in breadth-first order. Only the truth signature matters. -/
def explore (t : Table) (limit : Nat) : Result := Id.run do
  if t.eligible == 0 then return {status := "no_samples"}
  let some root := t.base | return {status := "entry_conflict"}
  let mut states : Array (Signature × List Atom) := #[(root,[])]
  let mut seen : Std.HashSet Signature := {root}
  let mut branches := 0
  for i in [:limit] do
    let some (v,path) := states[i]? | break
    if v.pre == v.consequent then
      -- Keep the rewrite theorem in vocabulary order even when two
      -- counterexamples arrive in the opposite order.
      let chosen := t.columns.toList.filterMap fun (a,_) =>
        if path.contains a then some a else none
      return ⟨"candidate", chosen, i+1, branches⟩
    let fail := (v.pre ^^^ v.consequent).log2
    for (atom,mask) in t.columns do
      if mask.pre.testBit fail then continue
      branches := branches + 1
      let next := v.meet mask
      unless seen.contains next do
        seen := seen.insert next
        states := states.push (next,atom::path)
  return {status := if states.size > limit then "budget" else "no_candidate",
          explored := min states.size limit, branches}

def solve (t : Table) (limit : Nat) : Result :=
  match t.reduce with
  | some reduced => explore reduced limit
  | none => {status := "no_candidate"}

structure Discovery where
  result : Result
  counterexamples : Array (Nat × Phase × List Atom) := #[]
  tabulated : Nat := 0
  signatures : Nat := 0
  survivors : Option Nat := none

/-- Learn on demand. A candidate fitting the current rows is tested against
all supplied rows. Every failure adds a new row. Rebuild signatures from
scratch so tests that agreed earlier can become distinct. After six failures
use the entire table to bound the cost of rebuilding it. -/
def discover (p : Problem X S) (base : Candidate X S) (ms : List (Measure X S))
    (samples : List (X × S)) (limit : Nat) : Discovery := Id.run do
  unless samples.any (p.allowed ·.1) do return {result := {status := "no_samples"}}
  if limit == 0 then return {result := {status := "budget"}}
  let mut current : Discovery := {result := {status := "candidate", explored := 1}}
  let mut pool := []
  for round in [:6] do
    let best := current.result
    let inv := if best.parts.isEmpty then base else strengthen base ms best.parts
    let some (i,phase) := find? p inv samples | return current
    let some row := samples[i]? | return {result := {status := "budget"}}
    pool := if round == 5 then samples else row :: pool
    let t := tabulate p base ms pool
    let reduced := t.reduce
    let next := (reduced.map (explore · (limit - best.explored))).getD {status := "no_candidate"}
    current := {
      result := {next with explored := next.explored + best.explored,
                           branches := next.branches + best.branches}
      counterexamples := current.counterexamples.push (i,phase,best.parts)
      tabulated := pool.length
      signatures := t.columns.size
      survivors := reduced.map (·.columns.size) }
    unless next.status == "candidate" do return current
  return current

open Lean Elab Command

/-- Retain only rows needed to defeat a cheaper expression. An empty result
is meaningful for zero conjuncts. Skip a potentially expensive certificate
rather than hiding an unbounded enumeration in a proof command. -/
def teachingSet? (p : Problem X S) (base : Candidate X S) (ms : List (Measure X S))
    (samples : List (X × S)) (n : Nat) (cap := 128) : Option (List Nat) := Id.run do
  let terms := language ms.length
  let mut count := 0
  for _ in [:n] do
    count := 1 + count * terms.length
    if count > cap then return none
  let mut core := []
  let mut ids := []
  for other in shorter terms n do
    let test := strengthen base ms other
    if (find? p test core).isSome then continue
    let some (i,_) := find? p test samples | return none
    let some r := samples[i]? | return none
    core := r::core
    ids := i::ids
  return some ids.reverse

private def atomSyntax (a : Atom) : CommandElabM Term := do
  let l := Syntax.mkNumLit (toString a.left)
  let r := Syntax.mkNumLit (toString a.right)
  let eq ← if a.eq then `(true) else `(false)
  `(Atom.mk $l $r $eq)

private def render (ms : List (Measure X S)) (a : Atom) : String :=
  let label (i : Nat) := (ms[i]?.map (·.label)).getD "?"
  label a.left ++ (if a.eq then " = " else " ≤ ") ++ label a.right

private def phaseName : Phase → String
  | .entry => "entry" | .step => "step" | .exit => "exit"

/-- Reconstruct a sequential elimination trace from original rows,
without relying on the compressed table or traversal order. -/
def explain? (p : Problem X S) (base : Candidate X S) (ms : List (Measure X S))
    (samples : List (X × S)) : Option (Array (Nat × Phase × List Atom)) := Id.run do
  let mut pool := language ms.length
  let mut trace := #[]
  for _ in [:pool.length+1] do
    let some (i,phase) := find? p (strengthen base ms pool) samples | return none
    let some (x,s) := samples[i]? | return none
    let some keep := pruneRow p base ms pool x s | return some (trace.push (i,phase,[]))
    trace := trace.push (i,phase,pool.filter fun a => !keep.contains a)
    pool := keep
  return none

private def witness [ToJson X] [ToJson S] (p : Problem X S) (x : X) (s : S)
    (phase : Phase) : List (String × Json) :=
  [("phase",toJson (phaseName phase)), ("input",toJson x)] ++ match phase with
    | .entry => [("head",toJson (p.start x))]
    | .step => [("head",toJson s), ("next",toJson (p.next x s))]
    | .exit => [("head",toJson s)]

private def attempt [Inhabited X] [Inhabited S] [ToJson X] [ToJson S]
    (p : Problem X S) (base : Candidate X S)
    (ms : List (Measure X S)) (samples : List (X × S)) (limit : Nat)
    (tag task keep features cases : Name) (expanded : Bool) : CommandElabM String := do
  let trace := discover p base ms samples limit
  let result := trace.result
  let counters := trace.counterexamples.map fun (i,phase,prior) =>
    let (x,s) := samples[i]!
    Json.mkObj (witness p x s phase ++ [("row",toJson i), ("refuted",toJson (prior.map (render ms)))])
  let common := [("kind",toJson "invariant_search"), ("candidate",toJson tag.toString),
    ("grammar",toJson (if expanded then "with_sums" else "comparisons")),
    ("problem",toJson task.toString), ("requires",toJson keep.toString),
    ("samples",toJson samples.length), ("comparisons",toJson (language ms.length).length),
    ("tabulated",toJson trace.tabulated), ("refinements",toJson counters),
    ("signatures",toJson trace.signatures), ("explored",toJson result.explored),
    ("survivors",toJson trace.survivors),
    ("branches",toJson result.branches), ("status",toJson result.status)]
  let spec := mkIdent task
  let fixed := mkIdent keep
  let original := mkIdent features
  let table ← if expanded then `((withSums $original)) else `($original)
  let points := mkIdent cases
  if result.status == "no_candidate" || result.status == "entry_conflict" then
    let some trail := explain? p base ms samples | throwError "could not recheck conjunction failure"
    let tests ← trail.mapM fun (i,_,_) => do
      let n := Syntax.mkNumLit (toString i)
      `($points[$n]!)
    let bound := mkIdent (tag ++ if expanded then `sumsImpossible else `impossible)
    let cert ← checkedTheorem bound.getId (← `(theorem $bound :
        NoConjunction $spec $fixed $table :=
      excluded $spec $fixed $table [$tests,*] (by decide +kernel)))
    let lessons := trail.map fun (i,phase,removed) =>
      let (x,s) := samples[i]!
      Json.mkObj (witness p x s phase ++ [("row",toJson i),
        ("eliminated",toJson (removed.map (render ms)))])
    logInfo (Json.mkObj (common ++ [("theorem",cert),("lessons",toJson lessons)])).compress
    return result.status
  unless result.status == "candidate" do
    logInfo (Json.mkObj common).compress
    return result.status
  let inv := strengthen base ms result.parts
  if (find? p inv samples).isSome then throwError "invariant search failed direct recheck"
  let goal := mkIdent tag
  let terms ← result.parts.toArray.mapM atomSyntax
  let parts ← `([$terms,*])
  elabCommand (← `(def $goal := strengthen $fixed $table $parts))
  let safety := mkIdent (tag ++ `safe)
  let safe ← checkedTheorem safety.getId (← `(theorem $safety :
      ∀ x s, $goal x s → $fixed x s := keeps $fixed $table $parts))
  let rewrite ← exposeFormula ((← getCurrNamespace) ++ tag) fixed table result.parts
  let mut metadata := [("rewrite",rewrite), ("conjuncts",toJson (result.parts.map (render ms))),
    ("atoms",toJson result.parts), ("safety",safe)]
  if let some ids := teachingSet? p base ms samples result.parts.length then
    let tests ← ids.toArray.mapM fun i => do
      let n := Syntax.mkNumLit (toString i)
      `($points[$n]!)
    let size := Syntax.mkNumLit (toString result.parts.length)
    let bound := mkIdent (tag ++ `lower)
    let cert ← checkedTheorem bound.getId (← `(theorem $bound :
        RulesOut $spec $fixed $table $size :=
      lower $spec $fixed $table $size [$tests,*] (by decide +kernel)))
    metadata := ("lowerBound",cert) :: ("teachingRows",toJson ids) :: metadata
  logInfo (Json.mkObj (common ++ metadata)).compress
  return result.status

/-- Escalate only after a kernel-checked language obstruction. A timeout,
an empty sample or a base that rejects entry cannot trigger widening. -/
def propose [Inhabited X] [Inhabited S] [ToJson X] [ToJson S]
    (p : Problem X S) (base : Candidate X S)
    (ms : List (Measure X S)) (samples : List (X × S)) (limit : Nat)
    (tag task keep features cases : Name) (sums : Bool) : CommandElabM Unit := do
  let status ← attempt p base ms samples limit tag task keep features cases false
  if sums && status == "no_candidate" then
    discard <| attempt p base (withSums ms) samples limit tag task keep features cases true

macro "cpp_learn_invariant " name:ident " for " task:ident &"requiring" base:ident
    " from " features:ident " on " samples:ident &"limit" budget:num widen:(&"with_sums")? : command =>
  `(run_cmd propose $task $base $features $samples $budget $(quote name.getId):term
                    $(quote task.getId):term $(quote base.getId):term
                    $(quote features.getId):term $(quote samples.getId):term $(quote widen.isSome):term)

end Theseus.Induction.Learn
