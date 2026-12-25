import Theseus.Interface.Decision
import Theseus.Interface.Execution

/-! A finite language of proof choices over all-order C++ obligations.
A library instantiates a plan at a concrete input. Only the public decision
key is sent to the strategy. The same strategy is shared by all cuts and
all inputs. Failure is always relative to the supplied library and keys. -/
namespace Theseus.Interface
open Logic

inductive Plan where
  | emit (z : Int)
  | closed
  | ask (key : Key) (yes no : Plan)
  deriving Repr

namespace Plan

/-- Connect results to a continuation. Later choices may depend on the
earlier branch. Only the selected continuation incurs obligations. -/
def bind (f : Int → Plan) : Plan → Plan
  | .closed => .closed
  | .emit z => f z
  | .ask k x y => .ask k (x.bind f) (y.bind f)

/-- Ordinary inference rules. Nothing about finite search occurs here. -/
inductive Derive (p : Program) (q : Test) (d : Strategy) : Plan → Prop where
  | result (z : Int) (run : To p q.start (.final (.normal z))) (post : z = q.expected) :
      Derive p q d (.emit z)
  | yes (h : d k = true) (go : Derive p q d x) : Derive p q d (.ask k x y)
  | no (h : d k = false) (go : Derive p q d y) : Derive p q d (.ask k x y)

def compile (want : Int) : Plan → Condition
  | .closed => .lit false
  | .emit z => .lit (z == want)
  | .ask k x y => .ask k (x.compile want) (y.compile want)

theorem normalize (p : Program) (q : Test) (d : Strategy) (t : Plan) :
    Derive p q d t ↔ q.Holds p ∧ (t.compile q.expected).eval d = true := by
  constructor
  · intro h
    induction h with
    | result z run post => subst z; exact ⟨run.sound,by simp [compile,Condition.eval]⟩
    | yes h _ ih | no h _ ih => simpa [compile,Condition.eval,h] using ih
  · rintro ⟨run,ok⟩
    induction t with
    | closed => contradiction
    | emit z =>
      have eq : z = q.expected := by simpa [compile,Condition.eval] using ok
      subst z
      exact .result _ (complete run) rfl
    | ask k x y hx hy =>
      cases e : d k
      · exact .no e (hy (by simpa [compile,Condition.eval,e] using ok))
      · exact .yes e (hx (by simpa [compile,Condition.eval,e] using ok))

end Plan

variable {X : Type}
abbrev Library (X : Type) := X → Plan

def Derivable (p : Program) (qs : List X) (test : X → Test) (lib : Library X) :=
  ∃ d : Strategy, ∀ x ∈ qs, Plan.Derive p (test x) d (lib x)

def requirements (test : X → Test) (lib : Library X) : List X → Condition
  | [] => .lit true
  | x :: xs => .conj ((lib x).compile (test x).expected) (requirements test lib xs)

theorem requirements_iff (qs : List X) (test : X → Test) (lib : Library X) (d : Strategy) :
    (requirements test lib qs).eval d = true ↔
      ∀ x ∈ qs, ((lib x).compile (test x).expected).eval d = true := by
  induction qs <;> simp_all [requirements,Condition.eval]

/-- The machine part is settled once for all candidate interfaces. A positive
table gives actual derivations. A negative decision excludes every table,
including policies never enumerated by an external search process. -/
theorem normalize (p : Program) (qs : List X) (test : X → Test) (lib : Library X) :
    Derivable p qs test lib ↔
      Claim p (qs.map test) ∧ (requirements test lib qs).search.isSome = true := by
  rw [Condition.exactSearch]
  constructor
  · rintro ⟨d,proof⟩
    constructor
    · intro q hq
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hq
      exact ((Plan.normalize ..).mp (proof x hx)).1
    · exact ⟨d,(requirements_iff ..).mpr fun x hx => ((Plan.normalize ..).mp (proof x hx)).2⟩
  · rintro ⟨claim,d,works⟩
    exact ⟨d,fun x hx => (Plan.normalize ..).mpr
      ⟨claim _ (List.mem_map.mpr ⟨x,hx,rfl⟩), (requirements_iff ..).mp works x hx⟩⟩

/-- A counterexample to an interface may be just a few selected obligations.
No assumptions about the other rows or about the correctness of search. -/
theorem insufficient {p : Program} {qs core : List X} {test : X → Test} {lib : Library X}
    (subset : ∀ x ∈ core, x ∈ qs)
    (bad : (requirements test lib core).search.isSome = false) :
    ¬ Derivable p qs test lib := by
  rintro ⟨d,proof⟩
  have ok := ((normalize p core test lib).mp ⟨d,fun x hx => proof x (subset x hx)⟩).2
  simp [bad] at ok

/-- The table itself is checked. An external solver may choose a different
one from `Condition.search`, without affecting acceptance. -/
theorem replay {p : Program} {qs : List X} {test : X → Test} {lib : Library X}
    (machine : Claim p (qs.map test)) (table : Condition.Table)
    (ok : (requirements test lib qs).eval (Condition.read table) = true) :
    ∀ x ∈ qs, Plan.Derive p (test x) (Condition.read table) (lib x) :=
  fun x hx => (Plan.normalize ..).mpr
    ⟨machine _ (List.mem_map.mpr ⟨x,hx,rfl⟩), (requirements_iff ..).mp ok x hx⟩

end Theseus.Interface
