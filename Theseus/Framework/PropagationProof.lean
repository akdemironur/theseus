import Theseus.Framework.Propagation

/-! No trace is trusted to prove induction. Interpret each expanded
conjunction over all abstract states, including arbitrary loop sizes. -/
namespace Theseus.Framework.Propagation

variable {p : Profile} {b : Box} {v : Point} {facts : List Atom}

structure Basis (p : Profile) (v : Point) : Prop where
  limit : v.x ≤ v.size + (p.pace-1)
  stride : v.x = p.pace*v.tick
  slots : v.paid = p.fee*v.tick

structure Verified (p : Profile) (b : Box) : Prop where
  positive : 0 < p.pace
  bounded : b.facts.length ≤ 128
  fixed : b.upper = .relative
  need : ∀ a ∈ required p, a ∈ b.facts
  valid : ∀ a ∈ b.facts, preserved p a = true

theorem verified (h : check p b = true) : Verified p b := by
  simp only [check,Bool.and_eq_true_iff,List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  exact ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩

theorem accepted {mode : Method} {fuel : Nat} (h : infer p mode fuel = .ok b) :
    Verified p b := by
  unfold infer at h
  simp only [bind,Except.bind,Bind.bind] at h
  split at h <;> simp_all only [pure,Pure.pure,Except.pure]
  all_goals
    repeat' first | split at h | contradiction | cases h; exact verified (by assumption)

theorem Basis.start (p : Profile) (n : Nat) : Basis p (start n) := by
  constructor <;> simp [Propagation.start]

theorem Basis.move (h : Basis p v) (go : v.x < v.size) :
    Basis p (move p v) := by
  constructor
  · simp only [Propagation.move]; omega
  · simp only [Propagation.move,h.stride,Nat.mul_add,Nat.mul_one]
  · simp only [Propagation.move,h.slots,Nat.mul_add,Nat.mul_one]

theorem Verified.read (ok : Verified p b) (h : holds b.facts v) : Basis p v := by
  have bound := h (.cap (p.pace-1)) (ok.need _ (by simp [required]))
  have x := h (.stride p.pace) (ok.need _ (by simp [required]))
  have fee := h (.slots p.fee) (ok.need _ (by simp [required]))
  exact ⟨of_decide_eq_true bound,of_decide_eq_true x,of_decide_eq_true fee⟩

private theorem Verified.write (ok : Verified p b) (h : Basis p v) : holds b.facts v := by
  intro a ha
  have proof := ok.valid a ha
  have bound := h.limit
  cases a <;> simp only [preserved,decide_eq_true_eq,beq_iff_eq] at proof
  · contradiction
  · simp only [Atom.test,decide_eq_true_eq]; omega
  · simp only [Atom.test,decide_eq_true_eq]; omega
  · simp only [Atom.test,proof,h.stride,decide_true]
  · simp only [Atom.test,proof,h.slots,decide_true]

theorem Verified.init (ok : Verified p b) (n : Nat) : holds b.facts (start n) :=
  ok.write (Basis.start _ _)

theorem Verified.step (ok : Verified p b) (before : holds b.facts v)
    (more : allowed p v .back) :
    holds b.facts (move p v) ∧ rank (move p v) < rank v := by
  change v.x < v.size at more
  have pos := ok.positive
  exact ⟨ok.write ((ok.read before).move more),by simp only [rank,move]; omega⟩

theorem Verified.stop (ok : Verified p b) (before : holds b.facts v)
    (done : allowed p v .exhausted) :
    v.size ≤ v.x ∧ v.x < v.size + p.pace ∧ v.paid = p.fee*v.tick := by
  have pos := ok.positive
  have cap := (ok.read before).limit
  exact ⟨done,by omega,(ok.read before).slots⟩

/-- Cover all three alternatives without replacing the physical facts
in the caller. Found and exhausted differ in both rank and final cost. -/
theorem Verified.cover (ok : Verified p b) (before : holds b.facts v)
    (edge : Branch) (legal : allowed p v edge) :
    match edge with
    | .back => holds b.facts (move p v) ∧ rank (move p v) < rank v ∧
        (move p v).paid = v.paid + charge p edge
    | .exhausted => rank v = 0 ∧ v.x < v.size + p.pace ∧
        charge p edge = if p.early then 2 else 0
    | .found => 0 < rank v ∧ p.early = true ∧ charge p edge = 3 := by
  cases edge with
  | back => exact ⟨(ok.step before legal).1,(ok.step before legal).2,rfl⟩
  | exhausted =>
    have endAt := ok.stop before legal
    exact ⟨Nat.sub_eq_zero_of_le endAt.1,endAt.2.1,rfl⟩
  | found => exact ⟨Nat.sub_pos_of_lt legal.2,legal.1,rfl⟩

theorem image_sound {u : Upper} (bound : u.covers p v) (go : v.x < v.size) :
    (image p u).covers p (move p v) := by
  cases u <;> simp only [Upper.covers,move,image] at bound ⊢ <;> constructor <;>
    first | trivial | omega

theorem widening_sound {u : Upper} {i : Nat} (h : (image p u).covers p v) :
    (widen p i u).covers p v := by
  simp only [widen]
  cases eq : image p u <;> rw [eq] at h
  · dsimp only
    repeat' split
    all_goals simp only [Upper.covers] at h ⊢; first | exact h | exact ⟨h.1,trivial⟩ |
      exact ⟨h.1,Nat.le_trans h.2 (Nat.le_max_left _ _)⟩
  · exact h

theorem fixed (ok : Verified p b) (h : holds b.facts v) (go : v.x < v.size) :
    b.upper.covers p (move p v) ∧ holds b.facts (move p v) := by
  rw [ok.fixed]
  exact ⟨⟨((ok.read h).move go).limit,trivial⟩,(ok.step h go).1⟩

/-- Checked examples constrain proposals. The negative example fails
for every invariant admitted by the checker, by its relative upper bound. -/
private theorem examples (ok : Verified p b) :
    holds b.facts (start 1) ∧
    (holds b.facts (start 1) → holds b.facts (move p (start 1))) ∧
    ¬holds b.facts (move p (start 0)) := by
  refine ⟨ok.init 1,fun h => (ok.step h (Nat.zero_lt_one)).1,?_⟩
  intro bad
  have pos := ok.positive
  have hi := (ok.read bad).limit
  simp only [move,start] at hi
  omega

theorem example_sound (ok : Verified p b) : constraints p b.facts = true := by
  obtain ⟨init,step,reject⟩ := examples ok
  have impossible : accepts b.facts (move p (start 0)) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact reject (List.all_eq_true.mp h)
  simp [constraints,impossible,show accepts b.facts (start 1) = true from List.all_eq_true.mpr init,
    show accepts b.facts (move p (start 1)) = true from List.all_eq_true.mpr (step init)]

theorem deleted {a : Atom} (mem : a ∈ pool) (gone : a ∉ deletion p) :
    (a.test (start 1) = false) ∨
    (a ≠ .exactEnd ∧ a.test (move p (start 1)) = false) ∨
    (a = .exactEnd ∧ a.test (move p (start 1)) = false) := by
  by_cases initial : a.test (start 1) = true
  · have bad : a.test (move p (start 1)) = false := by
      apply Bool.eq_false_iff.mpr
      intro good
      apply gone
      simp [deletion,List.foldl,trial,initial,good,mem]
    by_cases eq : a = .exactEnd
    · exact Or.inr (Or.inr ⟨eq,bad⟩)
    · exact Or.inr (Or.inl ⟨eq,bad⟩)
  · exact Or.inl (Bool.eq_false_iff.mpr initial)

/-- Any two successful arms denote the same set of concrete numeric
states, even if one retains redundant bounds that another omits. -/
theorem agree {c : Box} (a : Verified p b) (z : Verified p c) :
    holds b.facts v ↔ holds c.facts v :=
  ⟨fun h => z.write (a.read h),fun h => a.write (z.read h)⟩

end Theseus.Framework.Propagation
