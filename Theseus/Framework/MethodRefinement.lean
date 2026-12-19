import Theseus.Framework.GuardedMode

/-! A representation package links concrete method transitions to
    indexed contracts. Inspecting ownership may expose a branch witness
    but the certified path must cover every order for that witness. -/

noncomputable section
namespace Theseus.Framework
open Logic Logic.Indexed Library.Method Iris Iris.BI
local bi (IProp CppGF)

structure Model {σ : Type} (c : View σ) (β : Type) where
  relates : β → σ → Prop
  resources : GName → β → Assertion
  valid : Memory → β → Prop
  recover : ∀ {γ m q}, c.live m →
    iprop(heap γ m ∗ resources γ q ⊢ ⌜valid m q⌝)
  openState : ∀ γ x,
    iprop(c.own γ x ⊢ ∃ q, ⌜relates q x⌝ ∗ resources γ q)
  closeState : ∀ {γ x q}, relates q x → iprop(resources γ q ⊢ c.own γ x)

variable {σ β : Type} {c : View σ} {p : Program} {d : Definition p} {arg : Arg}
  {before after : σ} {v : Value} {W : Nat → Prop} {P Q : GName → Assertion}
  {m out : Memory} {γ : GName} {q q' : β} {rep : Model c β}

def Obligation (rep : Model c β) (d : Definition p) (arg : Arg) (γ : GName)
    (m : Memory) (q : β) (after : σ) (v : Value) (W : Nat → Prop)
    (P Q : GName → Assertion) :=
  ∀ (i : Info) (k : Code) (vs : Stack) (order : List Nat) (stack : Stack),
    gather order stack = (.ptr c.loc :: arg.values,vs) → Object.Ordinary k →
    m.blocks.size + arg.cost ≤ 2^31 →
    Certified γ p (.live (.invoke i d.key order :: k) stack m) m
      (iprop(rep.resources γ q ∗ P γ)) k vs (c.result γ m after v arg.cost W Q)

theorem Model.verify (rep : Model c β) (d : Definition p) (arg : Arg)
    (body : ∀ (γ : GName) (m : Memory) (q : β), c.live m → rep.relates q before →
      rep.valid m q → Obligation rep d arg γ m q after v W P Q) :
    Indexed.Method p d.key c arg.values before after v arg.cost W P Q Certified := by
  intro γ i k vs m order stack hd phase alive space A use
  iintro ⟨H,S,F⟩
  ihave ⟨%q,%matchQ,T⟩ := rep.openState _ _ $$ S
  ihave %ok := rep.recover alive $$ [$H $T]
  iapply body γ m q alive matchQ ok i k vs order stack hd phase space A use $$ [$H $T $F]

theorem Obligation.inspect {φ : Prop}
    (get : heap γ m ∗ rep.resources γ q ∗ P γ ⊢ ⌜φ⌝)
    (more : φ → Obligation rep d arg γ m q after v W P Q) :
    Obligation rep d arg γ m q after v W P Q := by
  intro i k vs order stack hd phase space
  exact Certified.inspect get (fun h => more h i k vs order stack hd phase space)

theorem Obligation.finish
    (run : MethodRun d c.loc arg m out v)
    (live : c.live out) (change : Changes m out arg.cost W)
    (relation : rep.relates q' after)
    (update : heap γ m ∗ rep.resources γ q ∗ P γ ⊢ |==>
      (heap γ out ∗ rep.resources γ q' ∗ Q γ)) :
    Obligation rep d arg γ m q after v W P Q := by
  intro i k vs order stack hd phase space
  refine Certified.lift (out := out) (e := .value v) (run _ _ _ _ _ hd phase space) ?_
  unfold View.result
  iintro H
  imod update $$ H with ⟨W,S,F⟩
  imodintro
  ihave S := rep.closeState relation $$ S
  iframe
  ipureintro
  exact ⟨rfl,rfl,live,change⟩

theorem Obligation.kept
    (run : MethodRun d c.loc arg m (padded m arg.cost) v)
    (runtime : m.constantFloor = none)
    (live : c.live (padded m arg.cost)) (relation : rep.relates q after) :
    Obligation rep d arg γ m q after v W P P := by
  refine Obligation.finish run live (Changes.holes m arg.cost W) relation ?_
  iintro ⟨H,F⟩
  imodintro
  iframe F
  iapply heap_retired runtime _ $$ H

end Theseus.Framework
