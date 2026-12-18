import Theseus.Scalar

namespace Theseus.Scalar

def Term.result? : Term → Option Value
  | .done v => some v
  | _ => none

theorem Term.result_iff : t.result? = some v ↔ t = Term.done v := by
  cases t <;> simp [Term.result?]

theorem Ready.unfinished (h : Ready any t a c) : t.result? = none := by
  cases h <;> rfl

def Join.unordered : Join → Bool
  | .free .. => true
  | _ => false

private theorem allows_iff (h : l.result? = none) :
    Allows any j l ↔ any && j.unordered := by
  constructor
  · intro ha
    cases ha with
    | free eq => simp [eq, Join.unordered]
    | ordered => contradiction
  · cases j <;> simp [Join.unordered]
    exact Allows.free

abbrev Pick := Action × Context

def Pick.under (u : Unary) (p : Pick) : Pick := (p.1, .under u p.2)
def Pick.left (j : Join) (r : Term) (p : Pick) : Pick := (p.1, .left j p.2 r)
def Pick.right (j : Join) (l : Term) (p : Pick) : Pick := (p.1, .right j l p.2)

/-- Enumerate just the next reductions. No permutations of an unexecuted
suffix are built. A completed left operand can open or close a gate. -/
def choices (any : Bool) : Term → List Pick
  | .done _ => []
  | .atom e => [(.eval e, .top)]
  | .one u t =>
    match t.result? with
    | some v => [(.apply u v, .top)]
    | none => (choices any t).map (Pick.under u)
  | .two j l r =>
    match l.result? with
    | none =>
      (choices any l).map (Pick.left j r) ++
        if any && j.unordered then (choices any r).map (Pick.right j l) else []
    | some v =>
      if j.demand v then
        match r.result? with
        | none => (choices any r).map (Pick.right j l)
        | some w => [(.combine j v w, .top)]
      else [(.short j v, .top)]

theorem choices_sound (h : (a, c) ∈ choices any t) : Ready any t a c := by
  induction t generalizing c with
  | done => contradiction
  | atom =>
    cases List.mem_singleton.mp h
    exact .atom
  | one u t ih =>
    rw [choices] at h
    split at h
    · rename_i v hv
      cases Term.result_iff.mp hv
      cases List.mem_singleton.mp h
      exact .apply
    · obtain ⟨⟨_, _⟩, hp, eq⟩ := List.mem_map.mp h
      cases eq
      exact .under (ih hp)
  | two j l r il ir =>
    rw [choices] at h
    split at h
    · rename_i hn
      rcases List.mem_append.mp h with hl | hr
      · obtain ⟨⟨_, _⟩, hp, eq⟩ := List.mem_map.mp hl
        cases eq
        exact .left (il hp)
      · split at hr
        · obtain ⟨⟨_, _⟩, hp, eq⟩ := List.mem_map.mp hr
          cases eq
          exact .right ((allows_iff hn).mpr (by assumption)) (ir hp)
        · contradiction
    · rename_i v hv
      cases Term.result_iff.mp hv
      split at h
      · rename_i gate
        split at h
        · obtain ⟨⟨_, _⟩, hp, eq⟩ := List.mem_map.mp h
          cases eq
          exact .right (.ordered gate) (ir hp)
        · rename_i w hw
          cases Term.result_iff.mp hw
          cases List.mem_singleton.mp h
          exact .combine gate
      · cases List.mem_singleton.mp h
        exact .short (Bool.eq_false_iff.mpr (by assumption))

theorem choices_complete (h : Ready any t a c) : (a, c) ∈ choices any t := by
  induction h with
  | atom | apply => exact .head _
  | combine h | short h => simp [choices, Term.result?, h]
  | under h ih =>
    rw [choices, h.unfinished]
    exact List.mem_map.mpr ⟨_, ih, rfl⟩
  | left h ih =>
    rw [choices, h.unfinished]
    exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_, ih, rfl⟩))
  | @right j l r a c allow h ih =>
    rw [choices]
    cases hl : l.result? with
    | none =>
      simp only [(allows_iff hl).mp allow, ite_true]
      exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_, ih, rfl⟩))
    | some v =>
      cases Term.result_iff.mp hl
      have gate : j.demand v = true := by
        cases allow with
        | free => rfl
        | ordered h => exact h
      simp only [gate, ite_true, h.unfinished]
      exact List.mem_map.mpr ⟨_, ih, rfl⟩

theorem mem_choices_iff : (a,c) ∈ choices any t ↔ Ready any t a c :=
  ⟨choices_sound, choices_complete⟩

theorem Ready.all (h : Ready any t a c) : Ready true t a c := by
  induction h with
  | right allow _ ih =>
    apply Ready.right _ ih
    cases allow with
    | free => exact .free rfl
    | ordered h => exact .ordered h
  | _ => constructor <;> assumption

/-- The selected reduction is the first unrestricted reduction. This
lets the search omit precisely one edge already provided by the machine. -/
theorem fixed_first (h : t.result? = none) :
    ∃ a c tail, choices false t = [(a,c)] ∧ choices true t = (a,c) :: tail := by
  induction t with
  | done => contradiction
  | atom => exact ⟨_, _, _, rfl, rfl⟩
  | one u t ih =>
    rw [choices, choices]
    split
    · exact ⟨_, _, _, rfl, rfl⟩
    · obtain ⟨a,c,tail,hf,ha⟩ := ih (by assumption)
      rw [hf, ha]
      exact ⟨_, _, _, rfl, rfl⟩
  | two j l r il ir =>
    rw [choices, choices]
    split
    · obtain ⟨a,c,tail,hf,ha⟩ := il (by assumption)
      rw [hf, ha]
      exact ⟨_, _, _, rfl, rfl⟩
    · split
      · split
        · obtain ⟨a,c,tail,hf,ha⟩ := ir (by assumption)
          rw [hf, ha]
          exact ⟨_, _, _, rfl, rfl⟩
        · exact ⟨_, _, _, rfl, rfl⟩
      · exact ⟨_, _, _, rfl, rfl⟩

end Theseus.Scalar
