import Theseus.Observation

namespace Theseus.Comparison

/-! Native comparisons on defined closed programs returning 0 through
255. The review is external evidence supplied by a researcher. Lean
checks the required fields and the model facts, not the truth of the
review or even that a supplied byte came from the claimed executable. -/

inductive Scope where
  | unassessed
  | incomplete (reason : String)
  | fragment (name : String)

inductive Reading where
  | unresolved
  | ambiguous (issue : String)
  | implementationDefined (choice : String)
  | specified

structure Review where
  scope : Scope := .unassessed
  reading : Reading := .unresolved
  target : String := ""
  translation : String := ""
  definedness : String := ""

/-- An implementation-defined choice additionally needs a recorded
resolution for the tested target. Ambiguities block escalation. -/
inductive Resolved : Reading → Prop where
  | specified : Resolved .specified
  | selected : choice ≠ "" → Resolved (.implementationDefined choice)

def Reviewed (b : Review) : Prop :=
  (∃ name, b.scope = .fragment name ∧ name ≠ "") ∧ Resolved b.reading ∧
    b.target ≠ "" ∧ b.translation ≠ "" ∧ b.definedness ≠ ""

private def approved (b : Review) : Bool :=
  let supported := match b.scope with
    | .fragment name => name != ""
    | _ => false
  let resolved := match b.reading with
    | .specified => true
    | .implementationDefined choice => choice != ""
    | _ => false
  supported && resolved && b.target != "" && b.translation != "" && b.definedness != ""

theorem approved_iff : approved b = true ↔ Reviewed b := by
  have hspec : Resolved .specified := .specified
  have impl : ∀ x, Resolved (.implementationDefined x) ↔ x ≠ "" :=
    fun _ => ⟨fun h => by cases h; assumption, .selected⟩
  have amb : ∀ x, ¬ Resolved (.ambiguous x) := by intro x h; cases h
  have unk : ¬ Resolved .unresolved := by intro h; cases h
  rcases b with ⟨(_|_|_), (_|_|_|_), _, _, _⟩ <;>
    simp [Reviewed, approved, and_assoc, hspec, impl, amb, unk]

def Expected (answers : List UInt8) (o : Outcome) : Prop :=
  ∃ n ∈ answers, o = .normal (Int.ofNat n.toNat)

/-- Justification for *investigating* an observation. The exact clean
oracle is checked against the relation in both directions. Extra faults,
unsupported paths, termination and out-of-range integers all block it. -/
def Candidate (p : Program) (b : Review) (answers : List UInt8) (native : UInt8) : Prop :=
  Reviewed b ∧ answers ≠ [] ∧ (∀ o, OutcomeOf p o ↔ Expected answers o) ∧ native ∉ answers

def potential (b : Review) (r : Exploration) (answers : List UInt8) (native : UInt8) : Bool :=
  approved b && r.complete && !answers.isEmpty &&
  r.outcomes.all (fun o => answers.any (fun n => normalResult n.toNat o)) &&
  answers.all (fun n => r.outcomes.any (normalResult n.toNat)) &&
  !answers.contains native

private theorem normal_iff : normalResult n o = true ↔ o = .normal n := by
  cases o <;> simp [normalResult]

private theorem clean_iff {r : Exploration} {answers : List UInt8} :
    (r.outcomes.all (fun o => answers.any (fun n : UInt8 => normalResult n.toNat o)) = true ∧
    answers.all (fun n => r.outcomes.any (normalResult n.toNat)) = true) ↔
    ∀ o, o ∈ r.outcomes ↔ Expected answers o := by
  simp only [List.all_eq_true, List.any_eq_true, normal_iff]
  constructor
  · rintro ⟨only, all⟩ o
    refine ⟨only o, ?_⟩
    rintro ⟨n, hit, rfl⟩
    obtain ⟨_, mem, rfl⟩ := all n hit
    exact mem
  · intro exactSet
    exact ⟨fun o => (exactSet o).mp,
      fun n hit => ⟨_, (exactSet _).mpr ⟨n, hit, rfl⟩, rfl⟩⟩

theorem potential_iff :
    potential b (explore p nodes fuel arity) answers native = true ↔
    (explore p nodes fuel arity).complete = true ∧ Candidate p b answers native := by
  simp only [potential, Bool.and_eq_true, approved_iff, Bool.not_eq_true',
    List.isEmpty_iff, ← Bool.not_eq_true, List.contains_iff_mem, Candidate]
  constructor
  · rintro ⟨⟨⟨⟨⟨approved, hc⟩, nonempty⟩, only⟩, all⟩, miss⟩
    exact ⟨hc, approved, nonempty, fun o =>
      (explore_iff hc).symm.trans (clean_iff.mp ⟨only, all⟩ o), miss⟩
  · rintro ⟨hc, approved, nonempty, hs, miss⟩
    obtain ⟨only, all⟩ := clean_iff.mpr fun o => (explore_iff hc).trans (hs o)
    exact ⟨⟨⟨⟨⟨approved, hc⟩, nonempty⟩, only⟩, all⟩, miss⟩

theorem Candidate.excludes (h : Candidate p b answers native) :
    ¬ OutcomeOf p (.normal (Int.ofNat native.toNat)) := by
  intro result
  obtain ⟨n, mem, eq⟩ := (h.2.2.1 _).mp result
  have same : native = n := UInt8.toNat_inj.mp (Int.ofNat_inj.mp (Outcome.normal.inj eq))
  exact h.2.2.2 (same.symm ▸ mem)

theorem Candidate.no_fault (h : Candidate p b answers native) (f : Fault) :
    ¬ OutcomeOf p (.fault f) := by
  intro result
  obtain ⟨n, _, eq⟩ := (h.2.2.1 _).mp result
  contradiction

end Theseus.Comparison
