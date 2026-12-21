import Theseus.Framework.Finite

/-! An operation table binds public models to single-cell reference
    functions. The domain is explicit and all transitions must stay in
    it. No implicit success case or default transition is added. -/
namespace Theseus.Framework.Finite
open Logic

structure Model (S A : Type) where
  raw : Int
  states : List S
  code : S → Int
  initial : S
  create : String
  created : Int
  actions : List A
  name : A → String
  next : A → S → S × Int
  release : String
  released : S → Int

variable {S A : Type} {p : Program}

def Model.keys (m : Model S A) :=
  m.create :: m.release :: m.actions.map m.name

/-- Raw storage and each abstract state have distinct representations.
    The public alphabet is finite, with no duplicate dispatch keys. -/
structure Sound (m : Model S A) : Prop where
  initial : m.initial ∈ m.states
  encodings : (m.raw :: m.states.map m.code).Nodup
  functions : m.keys.Nodup
  values : ∀ n ∈ m.raw :: m.created :: m.states.map m.code, Fits n
  closes : ∀ s ∈ m.states, Fits (m.released s)
  total : ∀ a ∈ m.actions, ∀ s ∈ m.states,
    (m.next a s).1 ∈ m.states ∧ Fits (m.next a s).2

abbrev Judgment := Program → String → Int → Int → Int → Prop

structure Table (J : Judgment) (m : Model S A) (p : Program) : Prop where
  sound : Sound m
  create : J p m.create m.raw (m.code m.initial) m.created
  release : ∀ s ∈ m.states, J p m.release (m.code s) m.raw (m.released s)
  step : ∀ a ∈ m.actions, ∀ s ∈ m.states,
    J p (m.name a) (m.code s) (m.code (m.next a s).1) (m.next a s).2

abbrev Interface := @Table S A RefSpec
abbrev Provider := @Table S A Direct

theorem Provider.expose {m : Model S A} (h : Provider m p) : Interface m p :=
  ⟨h.sound,Direct.public h.create,fun s hs => Direct.public (h.release s hs),
    fun a ha s hs => Direct.public (h.step a ha s hs)⟩

theorem eachNil {α : Type} {Q : α → Prop} : ∀ a ∈ ([] : List α), Q a := by
  simp

theorem eachCons {α : Type} {Q : α → Prop} {a : α} {xs : List α}
    (first : Q a) (more : ∀ x ∈ xs, Q x) : ∀ x ∈ a :: xs, Q x := by
  intro x hx
  rcases List.mem_cons.mp hx with eq | rest
  · exact eq.symm ▸ first
  · exact more x rest

/-- The visible sequence of abstract calls and returned integers. -/
def Model.run (m : Model S A) (s : S) : List A → S × List Int
  | [] => (s,[])
  | a :: rest =>
    let transition := m.next a s
    let tail := m.run transition.1 rest
    (tail.1,transition.2 :: tail.2)

/-- Recover the represented state after any legal finite prefix. -/
theorem Sound.invariant {m : Model S A} (h : Sound m) (xs : List A) (ok : xs ⊆ m.actions)
    (s : S) (valid : s ∈ m.states) : (m.run s xs).1 ∈ m.states := by
  induction xs generalizing s with
  | nil => exact valid
  | cons a xs ih =>
    have pair := List.cons_subset.mp ok
    exact ih pair.2 _ (h.total a pair.1 s valid).1

end Theseus.Framework.Finite
