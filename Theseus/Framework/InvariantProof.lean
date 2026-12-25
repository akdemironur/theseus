import Theseus.Framework.Invariant

/-! Universal replay for the bounded grammar. A trace can eliminate
candidates, but the retained atoms and rank have to pass independent
algebraic and structural checks. Nothing here assumes Pair.Closed. -/
namespace Theseus.Framework.Invariant
open Recurrence

/-- Exact closure of the available proof rules, parameterized by the
coefficient chosen by elimination. A surviving atom outside this set
is returned to the caller as an obligation, never silently dropped. -/
def core (d : Task) (c : Int) : List Atom :=
  [.linear .x d.pair.d,.curve c] ++ match d.form with
  | .interval => [.overshoot]
  | .reverse => [.split,.reverse]

def covered (d : Task) (c : Int) : List Atom :=
  [.nonneg .x,.nonneg .y] ++ core d c ++ match d.form with
  | .interval => []
  | .reverse => [.upper .x]

def target (d : Task) := match d.form with
  | .interval => Rank.distance
  | .reverse => Rank.remaining

def Script.coefficient (s : Script) : Option Int :=
  s.atoms.findSome? (fun a => match a with | .curve c => some c | _ => none)

private def included (xs ys : List Atom) := xs.all (fun a => decide (a ∈ ys))

/-- The cap is on attempts. Candidate exhaustion and an incomplete
proof are distinct diagnostics. Neither can produce a refutation. -/
inductive Residual
  | unavailableCurve
  | omitted (atoms ranks : Nat)
  | invalidBudget
  | missing (a : Atom)
  | unsupported (a : Atom)
  | arithmetic
  | missingRank (expected : Rank)
  deriving Repr, DecidableEq

def coefficientsOK (d : Task) (c : Int) : Prop :=
  0 < d.pair.d ∧ 0 ≤ d.pair.input.a ∧ 0 ≤ d.pair.intercept ∧
  d.pair.input.a*d.pair.d + c = 2*d.pair.intercept ∧
  (d.form = .reverse → d.pair.d = 1)

instance (d : Task) (c : Int) : Decidable (coefficientsOK d c) := by
  unfold coefficientsOK; infer_instance

def check (d : Task) (s : Script) (c : Int) : Bool :=
  decide (coefficientsOK d c) && included (core d c) s.atoms &&
    included s.atoms (covered d c) && decide (s.rank = some (target d))

def issues (d : Task) (b : Budget) (s : Script) : List Residual :=
  let na := (pool d).length - min b.atoms 128
  let nr := (ranks d).length - min b.ranks 32
  let obligations := match s.coefficient with
    | none => [Residual.unavailableCurve]
    | some c =>
      (if coefficientsOK d c then [] else [.arithmetic]) ++
      ((core d c).filter (fun a => decide (a ∉ s.atoms))).map Residual.missing ++
      (s.atoms.filter (fun a => decide (a ∉ covered d c))).map Residual.unsupported
  (if b.allowed then [] else [.invalidBudget]) ++
  (if na+nr = 0 then [] else [.omitted na nr]) ++ obligations ++
  (if s.rank = some (target d) then [] else [.missingRank (target d)])

structure Laws (d : Task) (s : Script) (c : Int) : Prop where
  parameters : coefficientsOK d c
  require : ∀ a ∈ core d c, a ∈ s.atoms
  discharge : ∀ a ∈ s.atoms, a ∈ covered d c
  rank : s.rank = some (target d)

variable {α : Type} {d : Task} {s : Script} {c : Int} {v : Point} {a : View α}

theorem certified (ok : check d s c = true) : Laws d s c := by
  simp only [check,included,List.all_eq_true,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1,ok.1.1.2,ok.1.2,ok.2⟩

structure Numeric (d : Task) (c : Int) (k : Nat) (v : Point) : Prop where
  count : v.x = d.pair.d * k
  total : 2*d.pair.d*v.y = d.pair.input.a*v.x*v.x + c*v.x

def Shape (d : Task) (a : View α) : Prop := match d.form with
  | .interval => a.point.x ≤ (a.limit : Int) + d.pair.d - 1
  | .reverse => a.todo.length + a.done.length = a.original.length ∧
    a.todo.reverse ++ a.done = a.original.reverse

/-- A legal view of the model binds the generated counter to the
processed prefix in a reversal. This is a projection, not a runtime
permission or a caller-supplied induction result. -/
def Model (d : Task) (a : View α) : Prop :=
  d.form = .reverse → a.tick = a.done.length ∧ a.limit = a.original.length

structure Facts (d : Task) (c : Int) (a : View α) : Prop where
  numeric : Numeric d c a.tick a.point
  shape : Shape d a

/-- Nonnegativity is derived from the retained polynomial, so the
checker can replay after either optional lower bound is removed. -/
theorem Numeric.nonneg {k : Nat} (h : Numeric d c k v) (par : coefficientsOK d c) :
    0 ≤ v.x ∧ 0 ≤ v.y := by
  obtain ⟨pos,mul,inc,eq,_⟩ := par
  have nn : 0 ≤ v.x := by rw [h.count]; exact Int.mul_nonneg (by omega) (by omega)
  refine ⟨nn,?_⟩
  by_cases zero : k = 0
  · have x : v.x = 0 := by simp [h.count,zero]
    have total := h.total
    simp [x] at total
    apply Int.not_lt.mp
    intro bad
    have lt := Int.mul_neg_of_pos_of_neg (by omega : 0 < 2*d.pair.d) (by omega : v.y < 0)
    omega
  · have le : d.pair.d ≤ v.x := by
      rw [h.count]
      simpa using Int.mul_le_mul_of_nonneg_left (by omega : (1:Int) ≤ k)
        (by omega : 0 ≤ d.pair.d)
    have rhs : 0 ≤ d.pair.input.a*v.x+c := by
      have mono := Int.mul_le_mul_of_nonneg_left le mul
      omega
    have total : 2*d.pair.d*v.y = (d.pair.input.a*v.x+c)*v.x := by
      rw [h.total,Int.add_mul]
    have positive := Int.mul_nonneg rhs nn
    apply Int.not_lt.mp
    intro bad
    have lt := Int.mul_neg_of_pos_of_neg (by omega : 0 < 2*d.pair.d) (by omega : v.y < 0)
    omega

theorem Numeric.next {k : Nat} (h : Numeric d c k v) (par : coefficientsOK d c) :
    Numeric d c (k+1) (d.pair.step v) := by
  have relation := par.2.2.2.1
  constructor
  · change v.x + d.pair.d = _
    rw [h.count,Int.natCast_succ,Int.mul_add,Int.mul_one]
  · rw [d.pair.normalize]
    change _ = d.pair.input.a*(v.x+d.pair.d)*(v.x+d.pair.d) + c*(v.x+d.pair.d)
    have old := h.total
    grind

theorem Facts.next (h : Facts d c a) (par : coefficientsOK d c) (model : Model d a)
    (yes : d.enabled a = true) : Facts d c (d.next a) := by
  have step := h.numeric.next par
  have own := h.shape
  cases kind : d.form with
  | interval =>
    simp only [Task.enabled,kind,decide_eq_true_eq] at yes
    simp only [Task.next,kind]
    refine ⟨step,?_⟩
    simp only [Shape,kind,scalar,Pair.step]
    omega
  | reverse =>
    obtain ⟨tick,limit⟩ := model kind
    simp only [Shape,kind] at own
    cases todo : a.todo with
    | nil => simp [Task.enabled,kind,todo] at yes
    | cons x xs =>
      rw [tick] at step
      simp only [Task.next,kind,todo]
      refine ⟨step,?_⟩
      simp only [Shape,kind,chains,List.length_cons]
      simp [todo] at own
      exact ⟨by omega,own.2⟩

variable [DecidableEq α]

theorem Laws.read (laws : Laws d s c) (ok : s.Holds d a) : Facts d c a := by
  have holds : ∀ atom ∈ core d c, atom.test d a = true :=
    fun atom h => ok _ (laws.require atom h)
  have x := holds (.linear .x d.pair.d) (by simp [core])
  have y := holds (.curve c) (by simp [core])
  refine ⟨⟨of_decide_eq_true x,of_decide_eq_true y⟩,?_⟩
  cases kind : d.form with
  | interval =>
    rw [Shape,kind]
    exact of_decide_eq_true (holds .overshoot (by simp [core,kind]))
  | reverse =>
    rw [Shape,kind]
    exact ⟨of_decide_eq_true (holds .split (by simp [core,kind])),
      of_decide_eq_true (holds .reverse (by simp [core,kind]))⟩

theorem Laws.write (laws : Laws d s c) (model : Model d a) (facts : Facts d c a) :
    s.Holds d a := by
  intro atom member
  have allowed := laws.discharge atom member
  have nn := facts.numeric.nonneg laws.parameters
  have own := facts.shape
  cases kind : d.form with
  | interval =>
    simp only [Shape,kind] at own
    simp [covered,core,kind] at allowed
    rcases allowed with rfl|rfl|rfl|rfl|rfl
    · exact decide_eq_true nn.1
    · exact decide_eq_true nn.2
    · exact decide_eq_true facts.numeric.count
    · exact decide_eq_true facts.numeric.total
    · exact decide_eq_true own
  | reverse =>
    simp only [Shape,kind] at own
    obtain ⟨tick,limit⟩ := model kind
    have stride := laws.parameters.2.2.2.2 kind
    have upper : a.point.x ≤ (a.limit : Int) := by
      rw [facts.numeric.count,stride,Int.one_mul,tick,limit]
      omega
    simp [covered,core,kind] at allowed
    rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact decide_eq_true nn.1
    · exact decide_eq_true nn.2
    · exact decide_eq_true facts.numeric.count
    · exact decide_eq_true facts.numeric.total
    · exact decide_eq_true own.1
    · exact decide_eq_true own.2
    · exact decide_eq_true upper

theorem Laws.advance (laws : Laws d s c) (ok : s.Holds d a)
    (model : Model d a) (yes : d.enabled a = true) :
    s.Holds d (d.next a) ∧ s.measure (d.next a) < s.measure a := by
  have next := (laws.read ok).next laws.parameters model yes
  refine ⟨laws.write ?_ next,?_⟩
  · intro kind
    cases todo : a.todo with
    | nil => simp [Task.enabled,kind,todo] at yes
    | cons x xs => simp [Task.next,kind,todo,chains]
  · cases kind : d.form with
    | interval =>
      have more : a.point.x < (a.limit : Int) := by simpa [Task.enabled,kind] using yes
      simp only [Script.measure,laws.rank,target,kind,Option.map_some,Option.getD_some,
        Rank.eval,Task.next,scalar]
      exact intervalDrop more laws.parameters.1
    | reverse =>
      cases todo : a.todo with
      | nil => simp [Task.enabled,kind,todo] at yes
      | cons x xs => simp [Script.measure,laws.rank,target,kind,Rank.eval,Task.next,todo,chains]

end Theseus.Framework.Invariant
