import Theseus.Examples
import Theseus.LifetimeBoundary
import Theseus.RunTrace

/-! The same class definitions illustrate failure in the inner subtree,
ordinary lexical cleanup and rollback of a completed nonleaf. -/
namespace Theseus.Lifetime.Examples
open RollbackTrace

inductive Case where
  | nested (escape : Bool)
  | complete
  | outer

/-- A and X share the scalar g. X calls the helper and catches a local
exception before it optionally throws a second, escaping exception.
Y alone fails in both nested variants. -/
def table (exampleCase : Case) : List Class :=
  let escape := match exampleCase with | .nested true => true | _ => false
  let inner := match exampleCase with | .nested _ => true | _ => false
  let outer := match exampleCase with | .outer => true | _ => false
  [{name := "Owner", members := ["A", "B"], fail := outer},
   {name := "A", members := [], effect := {put := some 40}},
   {name := "B", members := ["X", "Y"]},
   {name := "X", members := [], effect := {put := some 7, call := true, caught := true}, escape},
   {name := "Y", members := [], fail := inner}]

def sample (c : Case) := program (table c) "Owner"

theorem accepted (c : Case) : Verified (sample c) := by
  apply check_sound (table := table c) (n := "Owner")
  cases c with
  | nested e => cases e <;> rfl
  | _ => rfl

def owner : Ticket := ⟨⟨2, 0⟩, 0, dtor "Owner"⟩
def a : Ticket := ⟨⟨3, 0⟩, 0, dtor "A"⟩
def b : Ticket := ⟨⟨4, 0⟩, 0, dtor "B"⟩
def x : Ticket := ⟨⟨7, 0⟩, 0, dtor "X"⟩
def y : Ticket := ⟨⟨8, 0⟩, 0, dtor "Y"⟩

def word : Case → List Event
  | .nested escape => [.adopted a, .adopted x, .entered x] ++
      if escape then [] else [.entered a]
  | .complete => [.adopted a, .adopted x, .adopted y, .adopted b,
      .entered owner, .entered b, .entered y, .entered x, .entered a]
  | .outer => [.adopted a, .adopted x, .adopted y, .adopted b,
      .entered b, .entered y, .entered x, .entered a]

def result : Case → Outcome
  | .nested true => abort
  | _ => .normal 0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
theorem witness (c : Case) (mode : Policy) :
    Walk (sample c) mode (initial (sample c)) (word c) (.final (result c)) := by
  apply record_sound (fuel := 512)
  cases c with
  | nested e => cases e <;> decide +kernel
  | _ => decide +kernel

/-- The kernel witness supplies one execution. The safety theorem rules
out any alternative word or result. -/
theorem exact (c : Case)
    (mode : Policy) (w : List Event) (o : Outcome) :
    Walk (sample c) mode (initial (sample c)) w (.final o) ↔ w = word c ∧ o = result c := by
  constructor
  · intro run
    exact (accepted c).safe.unique run (witness c .fixed)
  · rintro ⟨rfl, rfl⟩
    exact witness c mode

/-- Every finite interruption also excludes the first sibling's entry
on the escaping path. -/
theorem every_prefix (c : Case)
    {mode : Policy} {s : State} {w : List Event}
    (path : Walk (sample c) mode (initial (sample c)) w s) :
    ∃ rest, word c = w ++ rest ∧ Walk (sample c) mode s rest (.final (result c)) := by
  obtain ⟨rest, o, tail, all⟩ := (accepted c).safe.extend path
  obtain ⟨eq, rfl⟩ := (exact c mode _ o).mp all
  exact ⟨_, eq.symm, tail⟩

/-- No incomplete owner or child appears as a successful transfer or as
a destructor entry, including on a trace cut inside a user destructor. -/
theorem incomplete (escape : Bool) {mode : Policy} {s : State} {w : List Event}
    (path : Walk (sample (.nested escape)) mode (initial (sample (.nested escape))) w s) :
    (∀ bad ∈ [owner, b, y], Event.adopted bad ∉ w ∧ Event.entered bad ∉ w) ∧
      (escape = true → Event.entered a ∉ w) := by
  obtain ⟨rest, eq, _⟩ := every_prefix _ path
  have sub : w ⊆ word (.nested escape) := by
    rw [eq]
    exact fun _ h => List.mem_append_left _ h
  have no : ∀ bad ∈ [owner, b, y],
      Event.adopted bad ∉ word (.nested escape) ∧ Event.entered bad ∉ word (.nested escape) := by
    cases escape <;> simp [word, owner, a, b, x, y]
  refine ⟨fun bad mem => ⟨fun had => (no bad mem).1 (sub had),
    fun had => (no bad mem).2 (sub had)⟩, ?_⟩
  rintro rfl had
  exact (by decide : Event.entered a ∉ word (.nested true)) (sub had)

private theorem occurs {c : Case} {mode : Policy} {s t : State} {w : List Event} {e : Event}
    (pre : Walk (sample c) mode (initial (sample c)) w s)
    (next : Walk (sample c) mode s [e] t) : e ∈ word c := by
  obtain ⟨_,eq,_⟩ := every_prefix c (pre.trans next)
  rw [eq]
  simp

/-- In particular B, Y and Owner never even reach a registration
instruction, irrespective of the destructor name on that instruction. -/
theorem registrations {escape : Bool} {mode : Policy} {d : String} {obj : Value}
    {k : Code} {vs : Stack} {m : Memory}
    (pre : Reaches (sample (.nested escape)) mode (initial (sample (.nested escape)))
      (.live (.register d obj :: k) vs m)) : obj = .loc a.addr ∨ obj = .loc x.addr := by
  obtain ⟨_,run,inv⟩ := lifetime_safety (accepted _) pre
  obtain ⟨addr,_,_,rfl,_,_,cases⟩ := inv.registration mode
  rcases cases with ⟨_,next⟩ | ⟨_,next⟩ <;>
    have mem := occurs run next <;> cases escape <;>
    simp [word, a, x] at mem ⊢ <;> grind

theorem dispatches {escape : Bool} {mode : Policy} {d : String} {obj : Value}
    {k : Code} {vs : Stack} {m : Memory}
    (pre : Reaches (sample (.nested escape)) mode (initial (sample (.nested escape)))
      (.live (.destroy d obj :: k) vs m)) :
    (d = x.dtor ∧ obj = .loc x.addr) ∨
    (escape = false ∧ d = a.dtor ∧ obj = .loc a.addr) := by
  obtain ⟨_,run,inv⟩ := lifetime_safety (accepted _) pre
  rcases progress (sample (.nested escape)) (.live (.destroy d obj :: k) vs m)
    with ⟨_,fin⟩ | ⟨_,_,st⟩
  · cases fin
  obtain ⟨_,_,_,debt,_,_,_,_,_,_,rfl,rfl,obs,_⟩ := inv.dispatch (step_sound (mode := mode) st)
  have next := Walk.single (step_sound (mode := mode) st)
  rw [obs] at next
  have mem := occurs run next
  cases escape <;> simp [word, a, x, Debt.ticket] at mem ⊢ <;> grind

end Theseus.Lifetime.Examples
