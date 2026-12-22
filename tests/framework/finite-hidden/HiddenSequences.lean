import HiddenTable
import Theseus.Framework.FiniteLink

/-! Forget even the types of the private inventory and coding when
    exposing observations of arbitrary complete sequences. -/
namespace Theseus.Framework.Finite
open Logic
variable {S A : Type} {p h : Program} {view : Contract S A}
  {states : List S} {code : S → Int} {answer : Int}

def Contract.run (view : Contract S A) (s : S) : List A → S × List Int
  | [] => (s, [])
  | a :: rest =>
    let next := view.next a s
    let tail := view.run next.1 rest
    (tail.1, next.2 :: tail.2)

def Contract.program (view : Contract S A) (xs : List A) :=
  view.create :: xs.map view.name ++ [view.release]

def Contract.results (view : Contract S A) (xs : List A) :=
  let trace := view.run view.initial xs
  view.created :: trace.2 ++ [view.released trace.1]

theorem Contract.install_run (s : S) (xs : List A) :
    (view.install states code).run s xs = view.run s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    simp only [Model.run, Contract.run, ih]
    rfl

open Iris Iris.BI
local bi (IProp CppGF)

/-- This proposition mentions no private coding, inventory or provider. -/
def Contract.Sequences (view : Contract S A) (p : Program) : Prop :=
  ∀ (xs : List A), xs ⊆ view.actions → ∀ (γ : GName) (mem : Memory) (id : String)
    (a : Addr) (g : Nat), mem.lookup id = .ok (.loc a) → Canonical mem a view.raw →
    mem.blocks.size ≤ 2^31 → ∀ (i j : Info) (k : Code) (vs : Stack) (R : Assertion),
    Triple γ p (.live (calls id i j (view.program xs) ++ k) vs mem)
      mem iprop(point γ a g view.raw ∗ R) k (pushes (view.results xs) vs)
      (fun e out w => iprop((⌜e = .fall ∧ out = mem ∧ w = [] ∧ out.blocks.size ≤ 2^31⌝ ∗
        point γ a g view.raw) ∗ R))

theorem Certified.publicSequences
    (installed : Certified (view.install states code) h p answer) :
    view.Sequences p := by
  intro xs ok
  have same : view.results xs = (view.install states code).results xs := by
    unfold Contract.results Model.results
    rw [Contract.install_run]
    rfl
  rw [same]
  exact installed.sequences xs ok

end Theseus.Framework.Finite
