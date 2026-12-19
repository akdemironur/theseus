import Theseus.Logic.IndexedRules

/-! A local rule that exposes its instruction segment to a surrounding
semantics. The implementation may inspect the initial resources before
choosing its path. The caller can frame an arbitrary disjoint resource. -/
noncomputable section
namespace Theseus.Logic.Indexed
open Iris Iris.BI
local bi (IProp CppGF)

abbrev Judgment := GName → Program → State → Memory → Assertion → Code → Stack → Ensures → Prop

/-- Eliminate each branch with its universal path and corresponding
resource update. All observables refer to the same branch. -/
def Certified (γ : GName) (p : Program) (s : State) (m : Memory)
    (P : Assertion) (k : Code) (vs : Stack) (Q : Ensures) : Prop :=
  ∀ A : Assertion, (∀ (B : Assertion) e out ev, Segment p s (resume k vs e out) ev →
    (heap γ m ∗ B ⊢ |==> (heap γ out ∗ Q e out ev)) → iprop(heap γ m ∗ B ⊢ A)) →
    iprop(heap γ m ∗ P ⊢ A)

namespace Certified
variable {γ : GName} {p : Program} {s : State} {m out : Memory} {P F : Assertion}
  {k : Code} {vs : Stack} {Q : Ensures} {e : Exit} {ev : Word}

theorem lift (path : Segment p s (resume k vs e out) ev)
    (update : heap γ m ∗ P ⊢ |==> (heap γ out ∗ Q e out ev)) :
    Certified γ p s m P k vs Q :=
  fun _ finish => finish P e out ev path update

theorem inspect {φ : Prop} (read : heap γ m ∗ P ⊢ ⌜φ⌝)
    (next : φ → Certified γ p s m P k vs Q) :
    Certified γ p s m P k vs Q := by
  intro A finish
  iintro H
  ihave %ok := read $$ H
  iapply next ok A finish $$ H

theorem rule (h : Certified γ p s m P k vs Q) : Rule γ p s m P k vs Q := by
  intro w Φ R next
  have cut := h iprop(R -∗ wp p s w Φ) (fun B e out ev path update => by
    iintro H F
    iapply Rule.lift path update w Φ R next
    iframe)
  iintro ⟨W,H,F⟩
  ihave C := cut $$ [$W $H]
  iapply C $$ F

theorem segment (h : Certified γ p s m P k vs Q) :
    heap γ m ∗ P ∗ F ⊢ |==> (∃ e out ev,
      ⌜Segment p s (resume k vs e out) ev⌝ ∗ heap γ out ∗ Q e out ev ∗ F) := by
  have cut := h iprop(|==> (∃ e out ev, ⌜Segment p s (resume k vs e out) ev⌝ ∗
      heap γ out ∗ Q e out ev)) (fun B e out ev path update => by
    iintro H
    imod update $$ H with H
    imodintro
    iexists e
    iexists out
    iexists ev
    iframe
    ipureintro
    exact path)
  iintro ⟨W,H,F⟩
  imod cut $$ [$W $H] with ⟨%e,%out,%ev,%path,W,H⟩
  imodintro
  iexists e
  iexists out
  iexists ev
  iframe
  ipureintro
  exact path

end Certified
end Theseus.Logic.Indexed
