import Theseus.CoreRules
import Lean.Elab.Tactic.Decide

/-! Manual outcome certificates for the local initialization follow-up.
No equality instance, state abstraction or change to the search policy is needed. -/
namespace LocalInit
open Theseus

/-- Keep every successor and retain any earlier final outcome. -/
def paths (p : Program) : Nat → State → List State
  | 0, s => [s]
  | _ + 1, .final o => [.final o]
  | n + 1, s@(.live ..) => (CoreLife.outgoing p s).flatMap (paths p n)

private theorem paths_iff (p : Program) (n : Nat) (s : State) (o : Outcome) :
    Reaches p .all s (.final o) ↔ ∃ t ∈ paths p n s, Reaches p .all t (.final o) := by
  induction n generalizing s with
  | zero => simp [paths]
  | succ n ih =>
    cases s with
    | final => simp [paths]
    | live =>
      simp only [paths, List.mem_flatMap, CoreLife.mem_outgoing]
      constructor
      · intro h
        cases h with
        | cons hs hr =>
          obtain ⟨t, ht, rest⟩ := (ih _).mp hr
          exact ⟨t, ⟨_, hs, ht⟩, rest⟩
      · rintro ⟨t, ⟨u, hs, ht⟩, rest⟩
        exact .cons hs ((ih u).mpr ⟨t, ht, rest⟩)

/-- Compare the full frontier at each proposed join to a nonempty row
of copies of its first state. The final row checks the outcome itself. -/
def rows (p : Program) (z : Int) (uniform : Bool) : List Nat → State → List (List State)
  | [], s => [[if uniform then .final (.normal z) else s]]
  | n::ns, s =>
    let row := paths p n s
    let t := row.headD s
    (if uniform then t :: row.tail.map (fun _ => t) else row) :: rows p z uniform ns t

private theorem rows_iff (p : Program) (z : Int) (ns : List Nat) (s : State)
    (h : rows p z false ns s = rows p z true ns s) (o : Outcome) :
    Reaches p .all s (.final o) ↔ o = .normal z := by
  induction ns generalizing s with
  | nil =>
    simp [rows] at h
    subst s
    constructor
    · intro reached
      cases reached with
      | refl => rfl
      | cons hs _ => cases hs
    · rintro rfl
      exact .refl
  | cons n ns ih =>
    simp only [rows, Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at h
    obtain ⟨eq, rest⟩ := h
    let t := (paths p n s).headD s
    have same (u : State) : u ∈ paths p n s ↔ u = t := by
      conv => lhs; rw [eq]
      simp only [List.mem_cons, List.mem_map]
      exact ⟨fun h => h.elim id (fun ⟨_, _, e⟩ => e.symm), Or.inl⟩
    rw [paths_iff p n s o]
    simp only [same, exists_eq_left]
    exact ih t rest

theorem exact_outcomes (p : Program) (z : Int) (ns : List Nat)
    (h : rows p z false ns (initial p) = rows p z true ns (initial p)) (o : Outcome) :
    OutcomeOf p o ↔ o = .normal z := by
  rw [← rows_iff p z ns _ h]
  constructor
  · rintro ⟨_, path, final⟩
    cases final
    exact path
  · exact fun path => ⟨_, path, .done⟩

/-- Propose a join just before each fork on the first path.
Keep nearby forks in a single segment (e.g. the nested parity test).
These lengths are hints only. The proof checks every branch of every segment. -/
def plan (p : Program) : Nat → Nat → State → List Nat
  | 0, d, _ | _+1, d, .final _ => [d]
  | n+1, d, s@(.live ..) =>
    let next := CoreLife.outgoing p s
    if d ≥ 6 && next.length > 1 then d :: plan p n 1 (next.headD s)
    else plan p n (d+1) (next.headD s)

-- As in Theseus.Logic.Guard.guard_eq, use kernel reflexivity for large states.
open Lean Meta Elab Tactic in
elab "join_eq" : tactic =>
  closeMainGoalUsing `join_eq fun goal _ => do
    let goal ← instantiateMVars goal
    let some (_, _, rhs) := goal.eq? | throwError "expected equality"
    withOptions (Elab.async.set · false) <| mkAuxTheorem goal (← mkEqRefl rhs)

end LocalInit
