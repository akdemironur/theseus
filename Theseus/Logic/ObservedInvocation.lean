import Theseus.Logic.Invocation
import Theseus.Logic.IndexedLifetime

/-! A read-only call can still observe internal lifetime transitions.
Use its exact word and allow retired private storage in the result. -/
noncomputable section
namespace Theseus.Logic.Indexed
open Iris Iris.BI
local bi (IProp CppGF)

def retained (m : Memory) (count : Nat) (value : Value) (word : Word) (P : Assertion) : Ensures :=
  fun e out ev => iprop(⌜e = .value value ∧ ev = word ∧
    out = {m with blocks := Object.holes m.blocks count}⌝ ∗ P)

theorem Invocation.observed {p : Program} {γ : GName} {name : String} {args : Stack}
    {m : Memory} {P : Assertion} {ready : Prop} {k : Code} {vs : Stack}
    {count : Nat} {word : Word} {value : Value}
    (runtime : m.constantFloor = none)
    (read : heap γ m ∗ P ⊢ ⌜ready⌝)
    (run : ∀ i order stack, ready → gather order stack = (args,vs) →
      Segment p (.live (.invoke i name order :: k) stack m)
        (.live k (value :: vs) {m with blocks := Object.holes m.blocks count}) word) :
    Invocation γ p name args m P k vs (retained m count value word P) := by
  intro i order stack hd
  apply Rule.inspect read
  intro facts
  refine Rule.lift (out := {m with blocks := Object.holes m.blocks count}) (exit := .value value)
    (run i order stack facts hd) ?_
  unfold retained
  iintro ⟨W,H⟩
  imodintro
  iframe H
  isplitl [W]
  · iapply heap.transport (out := {m with blocks := Object.holes m.blocks count}) _ runtime $$ W
    intro j b hb
    exact (Object.holes_at (Array.getElem?_eq_some_iff.mp hb).choose count).trans hb
  ipureintro
  exact ⟨rfl,rfl,rfl⟩

end Theseus.Logic.Indexed
