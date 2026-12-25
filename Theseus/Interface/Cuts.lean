import Theseus.Interface.Calculus

/-! Eliminate actual silent C++ steps from a proof with intermediate cuts.
A proof may choose where to step. At a step the machine, not the proof,
chooses the successor. The same strategy still governs every continuation. -/
namespace Theseus.Interface
open Logic CoreLife

inductive Cut where
  | finish (rule : Plan)
  | ask (key : Key) (yes no : Cut)
  | advance (resume : State → Cut)

namespace Cut

inductive Derive (p : Program) (d : Strategy) (z : Int) : State → Cut → Prop where
  | finish (h : Plan.Derive p ⟨s,z⟩ d rule) : Derive p d z s (.finish rule)
  | yes (h : d key = true) (sub : Derive p d z s x) : Derive p d z s (.ask key x y)
  | no (h : d key = false) (sub : Derive p d z s y) : Derive p d z s (.ask key x y)
  | step (silent : ∀ t, Step p .all (.live k vs m) t → Quiet (.live k vs m) t)
      (sub : ∀ t, Step p .all (.live k vs m) t → Derive p d z t (resume t)) :
      Derive p d z (.live k vs m) (.advance resume)

/-- Conjoin constraints while retaining a plan that can be fed to the
ordinary library normalizer. Only a correct intermediate answer continues. -/
def requireAll (z : Int) : List Plan → Plan
  | [] => .emit z
  | r :: rs => r.bind (fun n => if n = z then requireAll z rs else .closed)

private theorem bind_ok (z : Int) (r rest : Plan) (d : Strategy) :
    ((r.bind (fun n => if n = z then rest else .closed)).compile z).eval d = true ↔
      (r.compile z).eval d = true ∧ (rest.compile z).eval d = true := by
  induction r with
  | closed => simp [Plan.bind,Plan.compile,Condition.eval]
  | emit n =>
    by_cases h : n = z <;> simp [Plan.bind,Plan.compile,Condition.eval,h]
  | ask k x y hx hy =>
    cases e : d k <;> simp [Plan.bind,Plan.compile,Condition.eval,e,hx,hy]

private theorem all_ok (z : Int) (rs : List Plan) (d : Strategy) :
    ((requireAll z rs).compile z).eval d = true ↔
      ∀ r ∈ rs, (r.compile z).eval d = true := by
  induction rs with
  | nil => simp [requireAll,Plan.compile,Condition.eval]
  | cons r rs ih => simp only [requireAll,bind_ok,ih,List.forall_mem_cons]

def lower (p : Program) (z : Int) (s : State) : Cut → Plan
  | .finish rule => rule
  | .ask key x y => .ask key (x.lower p z s) (y.lower p z s)
  | .advance resume =>
    match s with
    | .final _ => .closed
    | .live .. => requireAll z ((outgoing p s).map fun t => (resume t).lower p z t)

private theorem unroll (p : Program) (z : Int) (k : Code) (vs : Stack) (m : Memory) :
    (Test.mk (.live k vs m) z).Holds p ↔
      (∀ t, Step p .all (.live k vs m) t → Quiet (.live k vs m) t) ∧
      (∀ t, Step p .all (.live k vs m) t → (Test.mk t z).Holds p) := by
  constructor
  · intro h
    have path := complete h
    unfold To at path
    generalize eq : ([] : List RollbackTrace.Event) = w at path
    cases path with
    | next obs tail =>
      obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp eq.symm
      exact ⟨obs, fun t ht => To.sound (tail t ht)⟩
  · rintro ⟨quiet,tail⟩
    exact To.sound (Segment.next (w := []) (v := []) quiet fun t ht => complete (tail t ht))

/-- No depth bound occurs in this equivalence. A finite cut tree can end
at a symbolic proof of an arbitrarily long remaining execution. -/
theorem normalize (p : Program) (d : Strategy) (z : Int) (s : State) (c : Cut) :
    Derive p d z s c ↔ Plan.Derive p ⟨s,z⟩ d (c.lower p z s) := by
  induction c generalizing s with
  | finish rule => exact ⟨by rintro ⟨h⟩; exact h, .finish⟩
  | ask key x y hx hy =>
    rw [lower]
    constructor
    · intro h
      cases h with
      | yes e a => exact .yes e ((hx s).mp a)
      | no e a => exact .no e ((hy s).mp a)
    · intro h
      cases h with
      | yes e a => exact .yes e ((hx s).mpr a)
      | no e a => exact .no e ((hy s).mpr a)
  | advance resume ih =>
    cases s with
    | final o =>
      rw [lower]
      constructor <;> intro h <;> cases h
    | live k vs m =>
      rw [Plan.normalize,unroll]
      simp only [lower,all_ok,List.forall_mem_map,mem_outgoing]
      constructor
      · intro h
        cases h with
        | step quiet sub =>
          have each := fun t ht => (Plan.normalize ..).mp ((ih t t).mp (sub t ht))
          exact ⟨⟨quiet, fun t ht => (each t ht).1⟩, fun t ht => (each t ht).2⟩
      · rintro ⟨⟨quiet,done⟩,ok⟩
        exact .step quiet fun t ht => (ih t t).mpr ((Plan.normalize ..).mpr ⟨done t ht,ok t ht⟩)

variable {X : Type}

def library (p : Program) (test : X → Test) (cuts : X → Cut) : Library X :=
  fun x => (cuts x).lower p (test x).expected (test x).start

theorem family (p : Program) (xs : List X) (test : X → Test) (cuts : X → Cut) :
    (∃ d, ∀ x ∈ xs, Derive p d (test x).expected (test x).start (cuts x)) ↔
    Derivable p xs test (library p test cuts) := by
  simp only [Derivable, normalize, library]

/-- The proof of coverage has to account for every strategy, not just the
one found by the solver. Machine correctness remains universal even if the
decision conditions have finitely many representatives. -/
theorem representatives (p : Program) (xs : List X) (test : X → Test) (cuts : X → Cut)
    (covers : ∀ x, ∃ y ∈ xs, ∀ d,
      ((library p test cuts y).compile (test y).expected).eval d = true →
      ((library p test cuts x).compile (test x).expected).eval d = true) :
    (∃ d, ∀ x, Derive p d (test x).expected (test x).start (cuts x)) ↔
    (∀ x, (test x).Holds p) ∧
      (requirements test (library p test cuts) xs).search.isSome = true := by
  constructor
  · rintro ⟨d,ok⟩
    have finite := (family p xs test cuts).mp ⟨d,fun x _ => ok x⟩
    exact ⟨fun x => ((Plan.normalize ..).mp ((normalize ..).mp (ok x))).1,
      ((Interface.normalize ..).mp finite).2⟩
  · rintro ⟨machine,solved⟩
    obtain ⟨d,ok⟩ := (Condition.exactSearch _).mp solved
    refine ⟨d,fun x => (normalize ..).mpr ((Plan.normalize ..).mpr ⟨machine x,?_⟩)⟩
    obtain ⟨y,hy,transfer⟩ := covers x
    exact transfer d ((requirements_iff ..).mp ok y hy)

end Cut
end Theseus.Interface
