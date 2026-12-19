import Theseus.Logic.IndexedMethod

/-! Recover a normal return and the corresponding all-orders path
without disclosing any of the method's representation. -/
noncomputable section
namespace Theseus.Logic.Indexed
open Iris Iris.BI
local bi (IProp CppGF)

variable {σ : Type} {c : View σ} {p : Program} {name : String} {args : Stack}
  {before after : σ} {value : Value} {cost : Nat} {writes : Nat → Prop}
  {P Q : GName → Assertion} {m : Memory} {i : Info} {k : Code} {vs stack : Stack}
  {γ : GName} {R : Assertion} {order : List Nat}

theorem Method.segment
    (spec : Method p name c args before after value cost writes P Q Certified)
    (hd : gather order stack = (.ptr c.loc :: args,vs))
    (phase : Object.Ordinary k) (live : c.live m) (room : m.blocks.size + cost ≤ 2^31) :
    heap γ m ∗ c.own γ before ∗ P γ ∗ R ⊢ |==> (∃ out,
      ⌜To p (.live (.invoke i name order :: k) stack m) (.live k (value :: vs) out) ∧
        c.live out ∧ Changes m out cost writes⌝ ∗ heap γ out ∗ c.own γ after ∗ Q γ ∗ R) := by
  have rule := spec γ i k vs m order stack hd phase live room
  have path := rule.segment (F := R)
  unfold View.result at path
  iintro ⟨W,H,A,F⟩
  imod path $$ [$W $H $A $F] with ⟨%e,%out,%ev,%steps,W,⟨%facts,H,B⟩,F⟩
  obtain ⟨rfl,rfl,ready,effect⟩ := facts
  imodintro
  iexists out
  iframe
  ipureintro
  exact ⟨steps,ready,effect⟩

end Theseus.Logic.Indexed
