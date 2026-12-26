import Theseus.Interface.Induction

/-! Learn small conjunctions of comparisons. Search works on columns of
truth values. Lean checks refutations directly on the original problem. -/
namespace Theseus.Induction

variable {X S A : Type}

structure Measure (X S : Type) where
  label : String
  read : X → S → Nat

/-- Mutate the input of an existing postcondition at each candidate cut. -/
def segments (name : String) (data : X → List A) (score : X → List A → Nat)
    (cuts : List (Measure X S)) : List (Measure X S) :=
  ⟨name, fun x _ => score x (data x)⟩ :: cuts.flatMap fun c =>
    [⟨s!"{name}(take {c.label})", fun x s => score x ((data x).take (c.read x s))⟩,
     ⟨s!"{name}(drop {c.label})", fun x s => score x ((data x).drop (c.read x s))⟩]

namespace Learn

structure Atom where
  left : Nat
  right : Nat
  eq : Bool
  deriving DecidableEq, Repr, Lean.ToJson

def language (n : Nat) : List Atom := (List.range n).flatMap fun i =>
  (List.range n).flatMap fun j =>
    if i < j then [⟨i,j,true⟩, ⟨i,j,false⟩, ⟨j,i,false⟩] else []

def Atom.test (a : Atom) (l r : Nat) : Bool :=
  if a.eq then decide (l = r) else decide (l ≤ r)

def Atom.eval (a : Atom) (ms : List (Measure X S)) (x : X) (s : S) : Bool :=
  match ms[a.left]?, ms[a.right]? with
  | some l, some r => a.test (l.read x s) (r.read x s)
  | _, _ => false

def strengthen (base : Candidate X S) (ms : List (Measure X S))
    (parts : List Atom) : Candidate X S := fun x s =>
  base x s && parts.all fun a => a.eval ms x s

theorem keeps (base : Candidate X S) (ms : List (Measure X S))
    (parts : List Atom) (x : X) (s : S) (h : strengthen base ms parts x s) :
    base x s := (Bool.and_eq_true _ _ |>.mp h).1

/-- An independent lower bound. A few counterexamples can rule out every
shorter conjunction even for the full, infinite induction problem. -/
def shorter (atoms : List Atom) : Nat → List (List Atom)
  | 0 => []
  | n+1 => [] :: atoms.flatMap fun a => (shorter atoms n).map (a :: ·)

theorem short_iff (atoms : List Atom) (n : Nat) (xs : List Atom) :
    xs ∈ shorter atoms n ↔ xs.length < n ∧ ∀ x ∈ xs, x ∈ atoms := by
  induction n generalizing xs with
  | zero => simp [shorter]
  | succ n ih =>
    cases xs with
    | nil => simp [shorter]
    | cons a rest => simp [shorter, ih, and_left_comm, and_comm, and_assoc]

def RulesOut (p : Problem X S) (base : Candidate X S) (ms : List (Measure X S))
    (n : Nat) : Prop :=
  ∀ parts : List Atom, parts.length < n → (∀ a ∈ parts, a ∈ language ms.length) →
    ¬ Valid p (strengthen base ms parts)

theorem lower (p : Problem X S) (base : Candidate X S) (ms : List (Measure X S))
    (n : Nat) (examples : List (X × S))
    (kills : (shorter (language ms.length) n).all (fun parts =>
      examples.any fun r => (failure p (strengthen base ms parts) r.1 r.2).isSome)) :
    RulesOut p base ms n := by
  intro parts small wellFormed
  have h := List.all_eq_true.mp kills parts ((short_iff _ _ _).mpr ⟨small,wellFormed⟩)
  obtain ⟨⟨x,s⟩, _, hit⟩ := List.any_eq_true.mp h
  obtain ⟨phase,bad⟩ := Option.isSome_iff_exists.mp hit
  exact refute _ _ x s phase bad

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

/-- Every strengthening of a failing conjunction must reject the leaking
head. Adding conjuncts can never restore a rejected successor. Explore just
those children, in breadth-first order. Only the truth signature matters. -/
def solve (t : Table) (limit : Nat) : Result := Id.run do
  if t.eligible == 0 then return {status := "no_samples"}
  let some root := t.base | return {status := "entry_conflict"}
  let mut states : Array (Signature × List Atom) := #[(root,[])]
  let mut seen : Std.HashSet Signature := {root}
  let mut branches := 0
  for i in [:limit] do
    let some (v,path) := states[i]? | break
    if v.pre == v.consequent then
      return ⟨"candidate", path.reverse, i+1, branches⟩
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

end Learn
end Theseus.Induction

namespace Theseus.Induction.Learn

open Lean Elab Command
variable {X S : Type}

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

def propose [Inhabited X] [Inhabited S] (p : Problem X S) (base : Candidate X S)
    (ms : List (Measure X S)) (samples : List (X × S)) (limit : Nat)
    (tag task keep features cases : Name) : CommandElabM Unit := do
  let t := tabulate p base ms samples
  let result := solve t limit
  let common := [("kind",toJson "invariant_search"), ("candidate",toJson tag.toString),
    ("problem",toJson task.toString), ("requires",toJson keep.toString),
    ("samples",toJson samples.length), ("eligible",toJson t.eligible), ("comparisons",toJson t.width),
    ("signatures",toJson t.columns.size), ("explored",toJson result.explored),
    ("branches",toJson result.branches), ("status",toJson result.status)]
  unless result.status == "candidate" do
    logInfo (Json.mkObj common).compress
    return
  let inv := strengthen base ms result.parts
  if (find? p inv samples).isSome then throwError "invariant search failed direct recheck"
  let goal := mkIdent tag
  let spec := mkIdent task
  let fixed := mkIdent keep
  let table := mkIdent features
  let points := mkIdent cases
  let terms ← result.parts.toArray.mapM atomSyntax
  let parts ← `([$terms,*])
  elabCommand (← `(def $goal := strengthen $fixed $table $parts))
  let safety := mkIdent (tag ++ `safe)
  let safe ← checkedTheorem safety.getId (← `(theorem $safety :
      ∀ x s, $goal x s → $fixed x s := keeps $fixed $table $parts))
  let mut metadata := [("conjuncts",toJson (result.parts.map (render ms))),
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

macro "cpp_learn_invariant " name:ident " for " task:ident " requiring " base:ident
    " from " features:ident " on " samples:ident " limit " budget:num : command =>
  `(run_cmd propose $task $base $features $samples $budget $(quote name.getId):term
                    $(quote task.getId):term $(quote base.getId):term
                    $(quote features.getId):term $(quote samples.getId):term)

end Theseus.Induction.Learn
