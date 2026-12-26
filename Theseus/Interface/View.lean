import Theseus.Interface.Induction

/-! Which observations can possibly support an inductive invariant?
A path may change input or head whenever the observation stays equal.
Only the small path certificate is used by the negative theorem. -/
namespace Theseus.Induction

variable {X S K : Type}

abbrev View (X S K : Type) := X → S → K

/-- No restriction on the size or syntax of the predicate on observations. -/
def Visible (view : View X S K) (j : Candidate X S) : Prop :=
  ∀ x s y t, view x s = view y t → j x s = j y t

variable (p : Problem X S) (view : View X S K) [DecidableEq K]

/-- One row per loop head, including the bad exit. Each new row must
agree with the preceding successor on everything the invariant sees. -/
def conflict (k : K) : List (X × S) → Bool
  | [] => false
  | (x,s) :: rows =>
    p.allowed x && decide (k = view x s) &&
      (if p.guard x s then conflict (view x (p.next x s)) rows
       else rows.isEmpty && !p.post x s)

def blocked (x : X) (rows : List (X × S)) : Bool :=
  p.allowed x && conflict p view (view x (p.start x)) rows

/-- The repair must distinguish *at least one* of these transfers.
Individual transfers in a long path need not be necessary. -/
def separates (j : Candidate X S) (x : X) (s : S) : List (X × S) → Bool
  | [] => false
  | (y,t) :: rows => !(j x s == j y t) || separates j y (p.next y t) rows

theorem mustSeparate (x : X) (rows : List (X × S)) (bad : blocked p view x rows)
    (j : Candidate X S) (laws : Valid p j) : separates p j x (p.start x) rows := by
  obtain ⟨hx, path⟩ := Bool.and_eq_true _ _ |>.mp bad
  suffices ∀ y s, j y s → conflict p view (view y s) rows → separates p j y s rows from
    this x _ (laws.entry _ hx) path
  clear path bad
  induction rows with
  | nil => simp [conflict]
  | cons a rest ih =>
    obtain ⟨z,t⟩ := a
    intro y s h route
    simp only [conflict, Bool.and_eq_true] at route
    by_cases hit : j z t = true
    · cases g : p.guard z t with
      | false => simp [g, laws.exit _ _ route.1.1 hit g] at route
      | true =>
        have tail := ih z _ (laws.step _ _ route.1.1 hit g) (by simpa [g] using route.2)
        simp [separates, tail]
    · simp [separates, h, hit]

theorem impossible (x : X) (rows : List (X × S)) (bad : blocked p view x rows)
    (j : Candidate X S) (laws : Valid p j) : ¬ Visible view j := by
  intro sees
  have split := mustSeparate p view x rows bad j laws
  obtain ⟨_, path⟩ := Bool.and_eq_true _ _ |>.mp bad
  suffices ∀ y s, conflict p view (view y s) rows → separates p j y s rows = false by
    simp [this _ _ path] at split
  clear path bad split
  induction rows with
  | nil => simp [separates]
  | cons a rest ih =>
    obtain ⟨z,t⟩ := a
    intro y s route
    simp only [conflict, Bool.and_eq_true, decide_eq_true_eq] at route
    simp only [separates, sees y s z t route.1.2, beq_self_eq_true, Bool.not_true, Bool.false_or]
    cases g : p.guard z t with
    | true => exact ih _ _ (by simpa [g] using route.2)
    | false =>
      have empty : rest = [] := by simpa [g] using (Bool.and_eq_true _ _ |>.mp
        (show rest.isEmpty && !p.post z t from by simpa [g] using route.2)).1
      simp [empty, separates]

/-- Exact for *all* finite paths, even on an infinite state space.
The converse uses classical choice to define the predicate on safe keys.
A finite sample that finds no conflict cannot invoke this direction. -/
theorem visible_iff :
    (∃ j, Valid p j ∧ Visible view j) ↔ ∀ x rows, blocked p view x rows = false := by
  classical
  constructor
  · rintro ⟨j,ok,h⟩ x rows
    cases b : blocked p view x rows with
    | true => exact (impossible p view x rows b j ok h).elim
    | false => rfl
  · intro clear
    let safe (k : K) := ∀ rows, conflict p view k rows = false
    refine ⟨fun x s => decide (safe (view x s)), ?_, ?_⟩
    · constructor
      · intro x allowed
        apply decide_eq_true
        intro rows
        simpa [blocked, allowed] using clear x rows
      · intro x s allowed ok guard
        apply decide_eq_true
        intro rows
        have h : safe (view x s) := of_decide_eq_true ok
        simpa [conflict, allowed, guard] using h ((x,s)::rows)
      · intro x s allowed ok guard
        have h : safe (view x s) := of_decide_eq_true ok
        simpa [conflict, allowed, guard] using h [(x,s)]
    · intro x s y t eq
      simp only [eq]

theorem noInvariant [DecidableEq X] [DecidableEq S] (x : X) (rows : List (X × S))
    (bad : blocked p (fun a b => (a,b)) x rows) (j : Candidate X S) : ¬ Valid p j := by
  intro ok
  apply impossible _ _ _ _ bad j ok
  rintro a b c d eq
  cases eq
  rfl

end Theseus.Induction

namespace Theseus.Induction

variable {X S K : Type}

structure Route where
  origin : Nat
  edges : List Nat
  deriving Repr, DecidableEq

structure SearchResult where
  path : Option Route
  reached : Nat
  inspected : Nat
  transfers : Nat
  bucketReads : Nat

/-- 0-1 BFS. Saturate actual steps before paying for another switch of
representative. The first conflict has the fewest switches on the supplied
graph. Each concrete head and each bucket is expanded at most once. -/
def searchView [DecidableEq K] [Hashable K] [DecidableEq X] [Hashable X]
    [DecidableEq S] [Hashable S] (p : Problem X S)
    (view : View X S K) (rows : Array (X × S)) : SearchResult := Id.run do
  let mut buckets : Std.HashMap K (Array (X × S)) := {}
  let mut index : Std.HashMap (X × S) Nat := {}
  let mut seen : Std.HashSet (X × S) := {}
  let mut expanded : Std.HashSet K := {}
  let mut queue : Array ((X × S) × Nat × List Nat) := #[]
  for (x,s) in rows, i in [:rows.size] do
    unless p.allowed x do continue
    if index.contains (x,s) then continue
    index := index.insert (x,s) i
    let start := (x,p.start x)
    unless seen.contains start do
      queue := queue.push (start,i,[])
      seen := seen.insert start
    let k := view x s
    buckets := buckets.alter k (fun old => some ((old.getD #[]).push (x,s)))
  let mut inspected := 0
  let mut reads := 0
  -- Each distinct state is an entry, a row, or a successor of a row.
  let cap := 3 * index.size + 1
  for cost in [:cap] do
    if queue.isEmpty then break
    for i in [:cap] do
      let some (point,root,path) := queue[i]? | break
      let some n := index[point]? | continue
      inspected := inspected + 1
      let (x,s) := point
      if p.guard x s then
        let t := (x,p.next x s)
        unless seen.contains t do
          seen := seen.insert t
          queue := queue.push (t,root,n::path)
      else if !p.post x s then
        return ⟨some ⟨root,(n::path).reverse⟩, seen.size, inspected, cost, reads⟩
    let mut next := #[]
    for ((x,s),root,path) in queue do
      let k := view x s
      if expanded.contains k then continue
      expanded := expanded.insert k
      for t in buckets.getD k #[] do
        reads := reads + 1
        unless seen.contains t do
          seen := seen.insert t
          next := next.push (t,root,path)
    queue := next
  return ⟨none, seen.size, inspected, 0, reads⟩

/-- Collect concrete loop heads through at most `fuel` transitions,
including the starting point and stopping at the first exit. -/
def traceFrom (p : Problem X S) (x : X) (s : S) : Nat → List S
  | 0 => [s]
  | n+1 => s :: if p.guard x s then traceFrom p x (p.next x s) n else []

/-- Generate probes from inputs alone. Reuse the locals from each run
with each allowed input and follow the resulting hypothetical continuations.
Rows are deduplicated per input. The fuel applies independently
to the prefix and suffix. Returned rows make no reachability claim. -/
def crossRuns [DecidableEq S] (p : Problem X S) (inputs : List X) (fuel : Nat) :
    List (X × S) :=
  let allowed := inputs.filter p.allowed
  let heads := (allowed.flatMap fun x => traceFrom p x (p.start x) fuel).eraseDups
  allowed.flatMap fun x =>
    ((heads.flatMap fun s => traceFrom p x s fuel).eraseDups.map fun s => (x,s))

/-- Independently replay the two concrete halves of a one-switch path.
The second half starts at a hypothetical head, which need not be reachable. -/
def drive (p : Problem X S) (x : X) (s : S) : Nat → S
  | 0 => s
  | n+1 => if p.guard x s then drive p x (p.next x s) n else s

theorem Valid.drive {p : Problem X S} {j : Candidate X S} (laws : Valid p j)
    {x : X} (allowed : p.allowed x) (s : S) (h : j x s) (n : Nat) :
    j x (Induction.drive p x s n) := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih =>
    unfold Induction.drive
    split
    · exact ih _ (laws.step _ _ allowed h (by assumption))
    · exact h

theorem forcedPair (p : Problem X S) (x y : X) (t : S) (a b : Nat)
    (hx : p.allowed x) (bad : badExit p y (drive p y t b)) (j : Candidate X S)
    (laws : Valid p j) : j x (drive p x (p.start x) a) = true ∧ j y t = false := by
  refine ⟨laws.drive hx _ (laws.entry x hx) a, ?_⟩
  simp only [badExit, Bool.and_eq_true, Bool.not_eq_true'] at bad
  cases holds : j y t with
  | false => rfl
  | true =>
    have kept := laws.drive bad.1.1 t holds b
    have := laws.exit _ _ bad.1.1 kept bad.1.2
    simp [this] at bad

open Lean Elab Command

private def rowAt (cases : Name) (n : Nat) : CommandElabM Term := do
  let samples := mkIdent cases
  let index := Syntax.mkNumLit (toString n)
  `($samples[$index]!)

private def certify (tag task key cases : Name) (r : Route) (concrete : Bool) :
    CommandElabM Json := do
  let goal := mkIdent tag
  let spec := mkIdent task
  let view := mkIdent key
  let entry ← rowAt cases r.origin
  let heads ← r.edges.toArray.mapM (rowAt cases)
  let rows ← `([$heads,*])
  if concrete then
    return ← checkedTheorem tag (← `(@[theseus_refutation] theorem $goal : ∀ j, ¬ Valid $spec j :=
      noInvariant $spec ($entry).1 $rows (by decide +kernel)))
  let path := mkIdent (tag ++ `path)
  discard <| checkedTheorem path.getId (← `(theorem $path :
      blocked $spec $view ($entry).1 $rows = true := by decide +kernel))
  let result ← checkedTheorem tag (← `(theorem $goal :
      ∀ j, Valid $spec j → ¬ Visible $view j :=
    impossible $spec $view ($entry).1 $rows $path))
  let child := tag ++ `separate
  let name := mkIdent child
  discard <| checkedTheorem child (← `(theorem $name :
      ∀ j, Valid $spec j → separates $spec j ($entry).1 (($spec).start ($entry).1) $rows :=
    mustSeparate $spec $view ($entry).1 $rows $path))
  return result

/-- Prioritize a genuine path through the supplied rows over a spliced
one. An exact path refutes the user-supplied model, not a C++ binary. -/
def diagnoseView [DecidableEq K] [Hashable K] [DecidableEq X] [Hashable X]
    [DecidableEq S] [Hashable S] [Inhabited X] [Inhabited S]
    [ToJson X] [ToJson S] [ToJson K] (p : Problem X S) (view : View X S K)
    (samples : List (X × S)) (tag task key cases : Name) : CommandElabM Unit := do
  let rows := samples.toArray
  let report := searchView p view rows
  let common := [("kind", toJson "view"), ("candidate", toJson key.toString),
    ("problem", toJson task.toString), ("samples", toJson rows.size),
    ("reached", toJson report.reached), ("inspected", toJson report.inspected),
    ("bucketReads", toJson report.bucketReads)]
  let some r := report.path | do
    logInfo (Json.mkObj (("status", toJson "not_refuted") :: common)).compress
    return
  let thm ← certify tag task key cases r (report.transfers == 0)
  let initial := rows[r.origin]!.1
  let mut prior := (initial,p.start initial)
  let mut switches := #[]
  let mut lastSwitch := 0
  for n in r.edges, step in [:r.edges.length] do
    let (x,s) := rows[n]!
    if prior ≠ (x,s) then
      lastSwitch := step
      switches := switches.push <| Json.mkObj [("step", toJson step),
        ("left", toJson prior), ("right", toJson (x,s)), ("equalOn", toJson (view x s))]
    if p.guard x s then prior := (x,p.next x s)
  let mut extra := []
  if switches.size == 1 then
    let a := lastSwitch
    let entry ← rowAt cases r.origin
    let point ← rowAt cases r.edges[a]!
    let len := Syntax.mkNumLit (toString a)
    let rest := Syntax.mkNumLit (toString (r.edges.length - a - 1))
    let child := tag ++ `pair
    let name := mkIdent child
    let spec := mkIdent task
    let pair ← checkedTheorem child (← `(theorem $name : ∀ j, Valid $spec j →
        j ($entry).1 (drive $spec ($entry).1 (($spec).start ($entry).1) $len) = true ∧
        j ($point).1 ($point).2 = false :=
      forcedPair $spec ($entry).1 ($point).1 ($point).2 $len $rest
        (by decide +kernel) (by decide +kernel)))
    extra := [("pairTheorem", pair)]
  let status := if report.transfers == 0 then "model_conflict" else "insufficient_view"
  let exitRow := rows[r.edges.getLast!]!
  logInfo (Json.mkObj (common ++ extra ++ [("status", toJson status), ("theorem", thm),
    ("origin", toJson r.origin), ("path", toJson r.edges), ("exit", toJson exitRow),
    ("separateOneOf", Json.arr switches)])).compress

macro "cpp_check_view " name:ident " for " task:ident &"observing" key:ident
    " on " samples:ident : command =>
  `(run_cmd diagnoseView $task $key $samples $(quote name.getId):term
                      $(quote task.getId):term $(quote key.getId):term $(quote samples.getId):term)

end Theseus.Induction
