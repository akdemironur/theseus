import Theseus.Interface.Exact

/-!
Joint choice of observations and admissible plans, for a fixed relation.
Features may be predicates or more general observations. A mask selects
features. A plan library selects which actions may be chosen at this cut.
-/
namespace Theseus.Interface
variable {X F V A : Type}

/-- Hidden values cannot be used to choose a rule. -/
def project (obs : F → X → V) (shown : F → Prop) (x : X) : {f // shown f} → V :=
  fun f => obs f.val x

def Enough (obs : F → X → V) (ok : X → A → Prop) (shown : F → Prop) (lib : A → Prop) :=
  Feasible (project obs shown) (fun x a => lib a ∧ ok x a)

/-- An exclusion need not mention all actions. An omitted action corresponds
to a positive literal in the resulting constraint on a candidate library. -/
structure Exclusion (ok : X → A → Prop) where
  anchor : X
  tested : A → Prop
  sample : A → X
  bad : ∀ a, tested a → ¬ ok (sample a) a

/-- Escaping a row requires an untested enabled plan OR a visible distinction.
This is a necessary condition, not by itself a proof of feasibility. -/
def Exclusion.hit {ok : X → A → Prop} (e : Exclusion ok) (obs : F → X → V)
    (shown : F → Prop) (lib : A → Prop) :=
  (∃ a, lib a ∧ ¬ e.tested a) ∨
  (∃ f a, shown f ∧ e.tested a ∧ obs f (e.sample a) ≠ obs f e.anchor)

/-- A verified plan gives a lower-bound constraint for every exclusion. -/
theorem necessity {obs : F → X → V} {ok : X → A → Prop} {shown : F → Prop}
    {lib : A → Prop} (h : Enough obs ok shown lib) (e : Exclusion ok) :
    e.hit obs shown lib := by
  classical
  obtain ⟨d,works⟩ := h
  let a := d (project obs shown e.anchor)
  by_cases t : e.tested a
  · right
    apply Classical.byContradiction
    intro miss
    have eq : project obs shown (e.sample a) = project obs shown e.anchor := by
      funext f
      exact Classical.byContradiction (fun ne => miss ⟨f.1,a,f.2,t,ne⟩)
    have good := (works (e.sample a)).2
    rw [eq] at good
    exact e.bad a t good
  · exact .inl ⟨a,(works e.anchor).1,t⟩

/-- Every infeasible mask and library miss at least one such constraint.
This semantic theorem uses choice. It does not decide whether ok holds. -/
theorem duality [Nonempty A] (obs : F → X → V) (ok : X → A → Prop)
    (shown : F → Prop) (lib : A → Prop) :
    Enough obs ok shown lib ↔ ∀ e : Exclusion ok, e.hit obs shown lib := by
  classical
  refine ⟨necessity, fun allHit => ?_⟩
  apply Classical.byContradiction
  intro fail
  obtain ⟨x,kill⟩ := (alternative (project obs shown) (fun x a => lib a ∧ ok x a)).mp fail
  let e : Exclusion ok := {
    anchor := x
    tested := lib
    sample := fun a => Classical.choose (kill a)
    bad := fun a ha good => (Classical.choose_spec (kill a)).2 ⟨ha,good⟩ }
  rcases allHit e with ⟨a,on,off⟩ | ⟨f,a,visible,_,ne⟩
  · exact off on
  · exact ne (congrFun (Classical.choose_spec (kill a)).1 ⟨f,visible⟩)

/-- A finite subset of rows can certify global optimality. The optimiser
can generate rows and a lower bound outside Lean. Both are checked here. -/
theorem optimum {obs : F → X → V} {ok : X → A → Prop} {shown : F → Prop}
    {lib : A → Prop} (cost : (F → Prop) → (A → Prop) → Nat)
    (positive : Enough obs ok shown lib) (rows : List (Exclusion ok))
    (cover : ∀ s l, cost s l < cost shown lib → ∃ e ∈ rows, ¬ e.hit obs s l) :
    Enough obs ok shown lib ∧
      ∀ s l, Enough obs ok s l → cost shown lib ≤ cost s l := by
  refine ⟨positive, fun s l feasible => Nat.le_of_not_lt ?_⟩
  intro cheaper
  obtain ⟨e,_,miss⟩ := cover s l cheaper
  exact miss (necessity feasible e)

/-- Two-input incompatibility tests alone are incomplete for overlapping
plans. Any two of these inputs admit a common action, but all three do not. -/
theorem triple :
    (∀ x y : Fin 3, ∃ a : Fin 3, x ≠ a ∧ y ≠ a) ∧
    ¬ Feasible (fun _ : Fin 3 => ()) (fun x a => x ≠ a) := by
  constructor
  · decide
  · rintro ⟨f,h⟩
    exact h (f ()) rfl
end Theseus.Interface
