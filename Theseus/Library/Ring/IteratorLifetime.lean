import Theseus.Library.Ring.IteratorResult

/-! The caller retains a separate owner ticket for the complete
iterator and each member. Dereference and movement borrow only its
field tickets. Destruction requires all five. -/
noncomputable section
namespace Theseus.Library.Ring
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

namespace IteratorResult

def storage (f : IteratorResult) (γ : GName) := iprop(
  owner γ f.root .auto (.record iteratorName) 1 ∗
  owner γ f.start .member .ulong 1 ∗
  owner γ (f.start+1) .member (.ptr (.record ringName)) 1)

structure Destroyed (f : IteratorResult) (m out : Memory) : Prop where
  scopes : out.scopes = m.scopes
  size : out.blocks.size = m.blocks.size
  retired : ∀ j, f.owns j → out.blocks[j]? = some none
  same : ∀ j, ¬ f.owns j → out.blocks[j]? = m.blocks[j]?

end IteratorResult

structure IteratorLifetime (I : IteratorView) where
  held : IteratorResult → Memory → Prop
  preserve : ∀ {f m out}, held f m →
    (∀ j b, f.owns j → m.blocks[j]? = some (some b) →
      ∃ cells, out.blocks[j]? = some (some {b with cells})) → held f out
  active : ∀ {f m}, held f m →
    ∃ b, m.blocks[f.root]? = some (some b) ∧ b.phase = .live
  bound : ∀ {f m}, held f m → f.start + 1 < m.blocks.size
  live : ∀ {f m}, held f m → m.constantFloor = none → I.live f.site m

theorem IteratorLifetime.changed {I : IteratorView} {A : IteratorLifetime I} {f : IteratorResult}
    {m out : Memory} {d : Nat} {W : Nat → Prop} (h : A.held f m) (step : Changes m out d W) :
    A.held f out :=
  A.preserve h (fun j b _ => step.shape j b)

def RetireIterator (p : Program) (I : IteratorView) (A : IteratorLifetime I) : Prop :=
  ∀ (f : IteratorResult) γ m a j k vs, A.held f m → m.constantFloor = none →
    Rule γ p (.live (.destroy "" (.loc f.site.loc) :: k) vs m) m
      iprop(I.own f.site γ a j ∗ f.storage γ) k vs
      (fun e out ev => iprop(⌜e = .fall ∧ ev = [] ∧ f.Destroyed m out⌝))

end Theseus.Library.Ring
