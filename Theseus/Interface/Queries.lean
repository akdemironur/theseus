import Theseus.Interface.View
import Theseus.Interface.Language

/-! Lower bounds for computing an invariant at one loop head. Which
measurements must any decision procedure inspect, even if it chooses
what to ask next based on the answers it has already received? -/
namespace Theseus.Induction.Queries

variable {X S K : Type}

def Hits (blocks : List (List Nat)) (reads : List Nat) : Prop :=
  ∀ b ∈ blocks, ∃ i ∈ reads, i ∈ b

/-- If the first block is hit at i, the remaining reads must hit every
block that doesn't contain i. An empty block rules out all read sets. -/
def lower (blocks : List (List Nat)) : Nat → Bool
  | 0 => true
  | k+1 => match blocks with
    | [] => false
    | b :: bs => b.all fun i => lower (bs.filter (!·.contains i)) k

theorem lower_sound (blocks : List (List Nat)) (reads : List Nat) (k : Nat)
    (bound : lower blocks k) (covers : Hits blocks reads) : k ≤ reads.length := by
  induction k generalizing blocks reads with
  | zero => omega
  | succ k ih =>
    cases blocks with
    | nil => simp [lower] at bound
    | cons b bs =>
      obtain ⟨i,used,member⟩ := covers b (by simp)
      have recovers : Hits (bs.filter (!·.contains i)) (reads.erase i) := by
        intro a ha
        simp only [List.mem_filter, Bool.not_eq_true', List.contains_eq_mem,
          decide_eq_false_iff_not] at ha
        obtain ⟨j,pick,hit⟩ := covers a (by simp [ha.1])
        have ne : j ≠ i := by rintro rfl; exact ha.2 hit
        exact ⟨j, (List.mem_erase_of_ne ne).mpr pick, hit⟩
      have smaller := ih _ _ (List.all_eq_true.mp bound i member) recovers
      rw [List.length_erase_of_mem used] at smaller
      have := List.length_pos_of_mem used
      omega

/-- A plan can branch on the answer to every previous read. -/
inductive Plan where
  | done (accept : Bool)
  | ask (i : Nat) (next : Nat → Plan)

def Plan.run (values : Nat → Nat) : Plan → Bool × List Nat
  | .done b => (b,[])
  | .ask i next =>
    let r := run values (next (values i))
    (r.1,i::r.2)

theorem Plan.agree (a b : Nat → Nat) (t : Plan)
    (eq : ∀ i ∈ (t.run a).2, a i = b i) : (t.run a).1 = (t.run b).1 := by
  induction t with
  | done => rfl
  | ask i next ih =>
    have same := eq i (by simp [run])
    simp only [run, ← same]
    exact ih _ fun j h => eq _ (by simpa [run] using Or.inr h)

variable (p : Problem X S) (view : View X S K) (ms : List (Measure X S))

def valueAt (x : X) (s : S) (i : Nat) :=
  ((ms[i]?).map (·.read x s)).getD 0

def eval (plan : K → Plan) : Candidate X S :=
  fun x s => ((plan (view x s)).run (valueAt ms x s)).1

def reads (plan : K → Plan) (x : X) (s : S) :=
  ((plan (view x s)).run (valueAt ms x s)).2

def differences (x y : X) (s : S) :=
  (List.range ms.length).filter fun i => valueAt ms x s i != valueAt ms y s i

variable [DecidableEq K]

def rivals (x : X) (s : S) (inputs : List X) (fuel : Nat) :=
  inputs.filter fun y => decide (view x s = view y s) && badExit p y (drive p y s fuel)

def blocks (x : X) (s : S) (inputs : List X) (fuel : Nat) :=
  (rivals p view x s inputs fuel).map fun y => differences ms x y s

/-- Each hypothetical continuation that refutes the invariant at y
forces an adaptive computation at x to read some distinguishing feature. -/
theorem mustHit (x : X) (steps : Nat) (inputs : List X) (fuel : Nat)
    (hx : p.allowed x) (plan : K → Plan) (ok : Valid p (eval view ms plan)) :
    let s := drive p x (p.start x) steps
    Hits (blocks p view ms x s inputs fuel) (reads view ms plan x s) := by
  intro s b hb
  obtain ⟨y,h,eq⟩ := List.mem_map.mp hb
  subst b
  simp only [rivals, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨pos,neg⟩ := forcedPair p x y s steps fuel hx h.2.2 _ ok
  apply Classical.byContradiction; intro miss
  have same : ∀ i ∈ reads view ms plan x s, valueAt ms x s i = valueAt ms y s i := by
    intro i used
    by_cases inside : i < ms.length
    · apply Classical.byContradiction; intro ne
      exact miss ⟨i,used,by simp [differences, inside, ne]⟩
    simp [valueAt, List.getElem?_eq_none (by omega : ms.length ≤ i)]
  have equal : eval view ms plan x s = eval view ms plan y s := by
    unfold eval
    rw [← h.2.1]
    exact Plan.agree _ _ _ same
  rw [neg] at equal
  exact Bool.false_ne_true (equal.symm.trans pos)

theorem bound (x : X) (steps : Nat) (inputs : List X) (fuel k : Nat)
    (hx : p.allowed x)
    (cost : lower (blocks p view ms x (drive p x (p.start x) steps) inputs fuel) k)
    (plan : K → Plan) (ok : Valid p (eval view ms plan)) :
    k ≤ (reads view ms plan x (drive p x (p.start x) steps)).length :=
  lower_sound _ _ k cost (mustHit p view ms x steps inputs fuel hx plan ok)


theorem blind (x : X) (steps : Nat) (inputs : List X) (fuel : Nat)
    (hx : p.allowed x)
    (empty : [] ∈ blocks p view ms x (drive p x (p.start x) steps) inputs fuel)
    (plan : K → Plan) : ¬ Valid p (eval view ms plan) := by
  intro ok
  obtain ⟨_,_,absurd⟩ := mustHit p view ms x steps inputs fuel hx plan ok [] empty
  exact List.not_mem_nil absurd

/-- Find a minimum hitting set of the finite family. Bound the number
of nodes allocated, including the root. Exponential in the worst case.
The search order and returned example are outside the proof. -/
def cover? (bs : List (List Nat)) (budget : Nat) : Option (List Nat) := Id.run do
  let mut queue := #[(bs,[])]
  for n in [:budget] do
    let some (rest,chosen) := queue[n]? | return none
    let b :: tail := rest | return some chosen.reverse
    for i in b do
      if queue.size ≥ budget then return none
      queue := queue.push (tail.filter (!·.contains i), i::chosen)
  return none

open Lean Elab Command

def diagnose [ToJson X] [ToJson S] (x : X) (steps : Nat) (inputs : List X)
    (fuel budget : Nat) (tag task key fields start cases : Name) : CommandElabM Unit := do
  let common := [("kind",toJson "query_bound"), ("candidate",toJson key.toString),
    ("problem",toJson task.toString), ("fields",toJson fields.toString),
    ("input",toJson x), ("steps",toJson steps)]
  unless p.allowed x do
    logInfo (Json.mkObj (("status",toJson "outside_domain") :: common)).compress
    return
  let s := drive p x (p.start x) steps
  let alts := rivals p view x s inputs fuel
  let bs := alts.map (differences ms x · s)
  let details := [("head",toJson s), ("alternatives",toJson alts), ("mustHit",toJson bs),
    ("labels",toJson (ms.map (·.label)))] ++ common
  let goal := mkIdent tag
  let spec := mkIdent task
  let obs := mkIdent key
  let values := mkIdent fields
  let seed := mkIdent start
  let tests := mkIdent cases
  let n := Syntax.mkNumLit (toString steps)
  let m := Syntax.mkNumLit (toString fuel)
  let head ← `(drive $spec $seed (($spec).start $seed) $n)
  if bs.isEmpty then
    logInfo (Json.mkObj (("status",toJson "not_refuted") :: details)).compress
    return
  if bs.contains [] then
    let thm ← checkedTheorem tag (← `(@[theseus_refutation] theorem $goal :
        ∀ plan, ¬ Valid $spec (eval $obs $values plan) :=
      blind $spec $obs $values $seed $n $tests $m (by decide +kernel) (by decide +kernel)))
    logInfo (Json.mkObj ([("status",toJson "insufficient_queries"),("theorem",thm)] ++ details)).compress
    return
  let some cover := cover? bs budget | do
    logInfo (Json.mkObj (("status",toJson "budget") :: details)).compress
    return
  let k := Syntax.mkNumLit (toString cover.length)
  let hits := mkIdent (tag ++ `hits)
  let hitThm ← checkedTheorem hits.getId (← `(theorem $hits :
      ∀ plan, Valid $spec (eval $obs $values plan) →
        Hits (blocks $spec $obs $values $seed $head $tests $m)
          (reads $obs $values plan $seed $head) :=
    mustHit $spec $obs $values $seed $n $tests $m (by decide +kernel)))
  let thm ← checkedTheorem tag (← `(theorem $goal :
      ∀ plan, Valid $spec (eval $obs $values plan) →
        $k ≤ (reads $obs $values plan $seed $head).length :=
    bound $spec $obs $values $seed $n $tests $m $k (by decide +kernel) (by decide +kernel)))
  logInfo (Json.mkObj ([("status",toJson "lower_bound"), ("theorem",thm), ("hits",hitThm),
    ("minimumReads",toJson cover.length), ("exampleCover",toJson cover)] ++ details)).compress

macro "cpp_query_bound " name:ident " for " task:ident &"observing" key:ident
    " from " fields:ident " at " seed:ident &"after" steps:num " on " samples:ident
    &"fuel" fuel:num &"limit" budget:num : command =>
  `(run_cmd diagnose $task $key $fields $seed $steps $samples $fuel $budget
                      $(quote name.getId):term $(quote task.getId):term $(quote key.getId):term
                      $(quote fields.getId):term $(quote seed.getId):term $(quote samples.getId):term)

end Theseus.Induction.Queries
