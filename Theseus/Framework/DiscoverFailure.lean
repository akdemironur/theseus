import Theseus.Framework.DiscoverDivision
import Batteries.Data.List.Basic

/-! Validate counterexamples to one affine implication. A witness refutes
the projected initiation, preservation or exit condition. It does not
establish a reachable C++ state or an execution. In particular, discovery
may have erased a non-affine test from a branch. -/
namespace Theseus.Framework.Buffer.Discovery.Failure
open Linear

structure Trial where
  width : Nat
  premises : List Form
  images : Option (List (Option Form))
  goal : Form

def entry (s : Space) (domain : List Form) (goal : Form) : Trial :=
  ⟨s.width, (s.axis 0).mul (-1) :: domain, some (s.images s.plan.locals), goal⟩

/-- An edge can carry extra pre-state columns for temporary quotients.
Its images refer to the same old vector and keep the original state order. -/
def step (s : Space) (domain inv : List Form) (e : Edge) (goal : Form) : Trial :=
  let width := (e.guards ++ e.next.filterMap id).foldl (fun n f => max n f.coeffs.length) s.width
  ⟨width, s.natural ++ domain ++ inv ++ e.guards, some e.next, goal⟩

def finish (s : Space) (domain inv exit : List Form) (goal : Form) : Trial :=
  ⟨s.width, s.natural ++ domain ++ inv ++ exit, none, goal⟩

/-- Short coefficient rows have implicit trailing zeros. Every use below
also checks there are enough coordinates for all explicit coefficients. -/
def eval (v : List Int) (f : Form) := (f.coeffs.zipWith (· * ·) v).sum + f.bias

def Models (v : List Int) (f : Form) : Prop :=
  f.coeffs.length ≤ v.length ∧ eval v f ≤ 0

def Image (v : List Int) (f : Option Form) (x : Int) : Prop :=
  ∃ row, f = some row ∧ row.coeffs.length ≤ v.length ∧ x = eval v row

def Applies (q : Trial) (v w : List Int) : Prop :=
  v.length = q.width ∧ (∀ f ∈ q.premises, Models v f) ∧
  (match q.images with
   | none => w = v
   | some fs => List.Forall₂ (Image v) fs w) ∧
  q.goal.coeffs.length ≤ w.length

def Valid (q : Trial) := ∀ v w, Applies q v w → eval w q.goal ≤ 0
def Violates (q : Trial) (v : List Int) := ∃ w, Applies q v w ∧ 0 < eval w q.goal

private def transform (v : List Int) : List (Option Form) → Option (List Int)
  | [] => some []
  | none :: _ => none
  | some f :: fs => if f.coeffs.length ≤ v.length then
      (transform v fs).map (eval v f :: ·) else none

private theorem mapped {v w : List Int} {fs : List (Option Form)} (h : transform v fs = some w) :
    List.Forall₂ (Image v) fs w := by
  induction fs generalizing w with
  | nil => simp [transform] at h; subst w; exact .nil
  | cons f fs ih =>
    cases f with
    | none => contradiction
    | some f =>
      simp only [transform] at h
      split at h
      · rename_i size
        obtain ⟨tail,ok,rfl⟩ := Option.map_eq_some_iff.mp h
        exact .cons ⟨f,rfl,size,rfl⟩ (ih ok)
      · contradiction

def check (q : Trial) (v : List Int) : Bool :=
  decide (v.length = q.width) &&
  q.premises.all (fun f => decide (f.coeffs.length ≤ v.length ∧ eval v f ≤ 0)) &&
  (match q.images with | none => some v | some fs => transform v fs).any
    (fun (w : List Int) => decide (q.goal.coeffs.length ≤ w.length ∧ 0 < eval w q.goal))

theorem sound {q v} (ok : check q v = true) : Violates q v := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Option.any_eq_true] at ok
  obtain ⟨⟨size,hs⟩,w,hw,fit,bad⟩ := ok
  refine ⟨w,⟨size,hs,?_,fit⟩,bad⟩
  cases h : q.images <;> rw [h] at hw
  · exact (Option.some.inj hw).symm
  · exact mapped hw

theorem refute {q v} (bad : Violates q v) : ¬ Valid q := by
  obtain ⟨w,step,pos⟩ := bad
  exact fun ok => (Int.not_lt_of_ge (ok v w step)) pos

theorem valid_no_hit {q} (h : Valid q) (v : List Int) : check q v = false :=
  Bool.eq_false_iff.mpr fun ok => refute (sound ok) h

/-- Odometer digits run through 0, 1, -1, 2, -2, 3, -3, with the first
coordinate changing fastest. Stop on carry out of the last coordinate. -/
private def advance : List Int → Option (List Int)
  | [] => none
  | x :: xs => if x = -3 then (advance xs).map (0 :: ·)
    else some ((if x > 0 then -x else 1-x) :: xs)

private def scan (q : Trial) : Nat → List Int → Option (List Int)
  | 0, _ => none
  | n+1, v => if check q v then some v else (advance v).bind (scan q n)

private theorem checked {q v w n} (h : scan q n v = some w) : check q w = true := by
  induction n generalizing v with
  | zero => contradiction
  | succ n ih =>
    simp only [scan] at h
    split at h
    · cases h
      assumption
    · obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp h
      exact ih hit

inductive Outcome where
  | missingImage | badWidth | exhausted | found (v : List Int)
  deriving Repr, DecidableEq

/-- Only a found vector can justify rejecting a row. Both budget
exhaustion and complete traversal of this finite box mean unknown. -/
def diagnose (q : Trial) (n : Nat) : Outcome := Id.run do
  let fs := q.images.getD []
  if fs.any Option.isNone then return .missingImage
  let width := (q.images.map List.length).getD q.width
  if q.goal.coeffs.length > width ||
      (q.premises ++ fs.filterMap id).any (fun f => f.coeffs.length > q.width) then return .badWidth
  if let some v := scan q n (List.replicate q.width 0) then return .found v
  return .exhausted

def search (q : Trial) (n : Nat) : Option (List Int) :=
  match diagnose q n with | .found v => some v | _ => none

theorem search_sound {q n v} (h : search q n = some v) : Violates q v := by
  unfold search diagnose at h
  simp only [Id.run] at h
  split at h <;> try contradiction
  rename_i hit
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  cases h
  cases hit
  exact sound (checked (by assumption))

/-- Preserve the input restrictions and all edges at every round.
A retained row has no witness within the bound. It may still be false. -/
def obligations (s : Space) (domain : List Form) (edges : List Edge)
    (pool : List Form) (row : Form) : List Trial :=
  entry s domain row :: edges.map fun e => step s domain pool e row

def round (s : Space) (domain : List Form) (edges : List Edge) (budget : Nat)
    (pool : List Form) : List Form :=
  pool.filter fun f => (obligations s domain edges pool f).all fun q => (search q budget).isNone

theorem removed {s domain edges budget pool f} (mem : f ∈ pool)
    (lost : f ∉ round s domain edges budget pool) :
    ∃ q ∈ obligations s domain edges pool f, ∃ v, Violates q v := by
  simp only [round, List.mem_filter, mem, true_and, List.all_eq_true, Option.isNone_iff_eq_none] at lost
  obtain ⟨q,bad⟩ := Classical.not_forall.mp lost
  obtain ⟨has,fail⟩ := Classical.not_imp.mp bad
  obtain ⟨v,hit⟩ := Option.ne_none_iff_exists'.mp fail
  exact ⟨q,has,v,search_sound hit⟩

def InductiveRows (s : Space) (domain : List Form) (edges : List Edge)
    (rows : List Form) : Prop :=
  ∀ f ∈ rows, Valid (entry s domain f) ∧ ∀ e ∈ edges, Valid (step s domain rows e f)

private theorem keep {s domain edges budget rows pool}
    (h : InductiveRows s domain edges rows) (sub : rows ⊆ pool) :
    rows ⊆ round s domain edges budget pool := by
  intro f hf
  refine List.mem_filter.mpr ⟨sub hf, List.all_eq_true.mpr ?_⟩
  intro q hq
  suffices valid : Valid q by
    cases hit : search q budget with
    | none => rfl
    | some v => exact False.elim (refute (search_sound hit) valid)
  rcases List.mem_cons.mp hq with rfl | next
  · exact (h f hf).1
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp next
  intro v w hv
  apply (h f hf).2 e he v w
  refine ⟨hv.1,?_,hv.2.2⟩
  intro a ha
  apply hv.2.1
  simp only [step, List.mem_append] at ha ⊢
  exact ha.imp_left (fun b => b.imp_right (fun c => sub c))

/-- Reconsider all rows under the weakened conjunction after each removal.
The original pool length suffices as a round limit. -/
def prune (s : Space) (domain : List Form) (edges : List Edge) (budget : Nat) :
    Nat → List Form → List Form
  | 0, pool => pool
  | k+1, pool =>
    let next := round s domain edges budget pool
    if next.length < pool.length then prune s domain edges budget k next else pool

theorem shrinking {s domain edges budget k pool} :
    (prune s domain edges budget k pool).Sublist pool := by
  induction k generalizing pool with
  | zero => exact List.Sublist.refl _
  | succ k ih =>
    simp only [prune]
    split
    · exact ih.trans List.filter_sublist
    · exact List.Sublist.refl _

/-- No inductive subcollection in this abstract domain can lose a member,
even when other rows are removed. No claim that the survivors are inductive. -/
theorem retain {s domain edges budget k rows pool}
    (h : InductiveRows s domain edges rows) (sub : rows ⊆ pool) :
    rows ⊆ prune s domain edges budget k pool := by
  induction k generalizing pool with
  | zero => exact sub
  | succ k ih =>
    simp only [prune]
    split
    · exact ih (keep h sub)
    · exact sub

theorem stable {s domain edges budget k pool} (size : pool.length ≤ k) :
    let result := prune s domain edges budget k pool
    round s domain edges budget result = result := by
  induction k generalizing pool with
  | zero =>
    have nil : pool = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero size)
    subst pool
    rfl
  | succ k ih =>
    simp only [prune]
    split
    · apply ih
      omega
    · rename_i done
      exact List.Sublist.eq_of_length_le List.filter_sublist (Nat.le_of_not_lt done)

end Theseus.Framework.Buffer.Discovery.Failure
