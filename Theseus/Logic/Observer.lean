import Theseus.Logic.IndexedMethod
import Theseus.Logic.IndexedLifetime

/-! Lift a non-mutating invocation to the public indexed method rule.
The semantic premise retires all private slots and the rule restores
every incoming ticket, including the argument frame. -/

noncomputable section
namespace Theseus.Logic.Indexed
open Iris Iris.BI
local bi (IProp CppGF)

variable {σ : Type} {c : View σ} {p : Program} {name : String} {args : Stack}
  {x : σ} {value : Value} {cost : Nat} {ready : Memory → Prop}

theorem Method.observer (X : GName → Assertion)
    (runtime : ∀ {m}, c.live m → m.constantFloor = none)
    (preserve : ∀ {m out}, c.live m → Changes m out cost (fun _ => False) → c.live out)
    (read : ∀ {γ m}, c.live m → heap γ m ∗ c.own γ x ∗ X γ ⊢ ⌜ready m⌝)
    (run : ∀ {m} (i : Info) order stack vs k, c.live m → ready m →
      gather order stack = (.ptr c.loc :: args,vs) → Object.Ordinary k →
      m.blocks.size + cost ≤ 2^31 →
      To p (.live (.invoke i name order :: k) stack m)
        (.live k (value :: vs) {m with blocks := Object.holes m.blocks cost})) :
    Method p name c args x x value cost (fun _ => False) X X := by
  intro γ i k vs m order stack hd phase live space
  apply Rule.inspect (read live)
  intro facts
  let out := {m with blocks := Object.holes m.blocks cost}
  have change : Changes m out cost (fun _ => False) := Changes.holes m cost _
  refine Rule.lift (out := out) (exit := .value value) (run i order stack vs k live facts hd phase space) ?_
  unfold View.result
  iintro ⟨W,H⟩
  imodintro
  iframe H
  isplitl [W]
  · iapply heap.transport _ (change.runtime (runtime live)) $$ W
    intro j b hb
    exact (Object.holes_at (Array.getElem?_eq_some_iff.mp hb).choose cost).trans hb
  ipureintro
  exact ⟨rfl,rfl,preserve live change,change⟩

end Theseus.Logic.Indexed
