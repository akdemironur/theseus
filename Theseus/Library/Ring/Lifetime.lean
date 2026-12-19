import Theseus.Library.Ring.Automatic

/-! Shared constructor and end-of-borrow contracts. Attachment hides
the identities of field declarations and the internal cleanup plan.
Changes to cell contents preserve those obligations. -/
noncomputable section
namespace Theseus.Library.Ring
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def Fresh.owns (f : Fresh) (j : Nat) :=
  j = f.bs.size ∨ f.bs.size+2 ≤ j ∧ j ≤ f.bs.size+6

structure Destroyed (f : Fresh) (m out : Memory) : Prop where
  scopes : out.scopes = m.scopes
  size : out.blocks.size = m.blocks.size
  retired : ∀ j, f.owns j → out.blocks[j]? = some none
  same : ∀ j, ¬ f.owns j → out.blocks[j]? = m.blocks[j]?

structure Attachment where
  held : Fresh → Memory → Prop
  preserve : ∀ {f m out}, held f m →
    (∀ j b, f.owns j → m.blocks[j]? = some (some b) →
      ∃ cells, out.blocks[j]? = some (some {b with cells})) → held f out
  active : ∀ {f m}, held f m →
    ∃ b, m.blocks[f.bs.size]? = some (some b) ∧ b.phase = .live
  bound : ∀ {f m}, held f m → f.bs.size + 6 < m.blocks.size

theorem Attachment.changed {A : Attachment} {f : Fresh} {m out : Memory} {d : Nat} {W : Nat → Prop}
    (h : A.held f m) (step : Changes m out d W) : A.held f out :=
  A.preserve h (fun j b _ => step.shape j b)

theorem Attachment.extend {A : Attachment} {f : Fresh} {m out : Memory} (h : A.held f m)
    (keep : ∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]?) : A.held f out :=
  A.preserve h fun j b _ hb =>
    ⟨b.cells,(keep j (Array.getElem?_eq_some_iff.mp hb).choose).trans hb⟩

def Physical (n : Nat) (cells xs : List Int) :=
  cells.length = n ∧ xs.length ≤ n ∧ ∃ head, head < n ∧
    ∀ i, i < xs.length → cells[(head + i) % n]? = xs[i]?

def Construct (p : Program) (V : View) (A : Attachment) : Prop :=
  ∀ (f : Fresh) γ (cells : List Int) (i : Info) left right k vs, i.ty = .record ringName →
    f.Arguments p cells.length left right →
    Range f.before f.base cells.length → Range.direct f.before f.base →
    0 < cells.length → cells.length ≤ 2^32 → f.bs.size + 10 ≤ 2^31 →
    Rule γ p (.live (.exec (f.stmt i left right) :: k) vs f.before) f.before
      (slice γ f.base f.gen cells) k vs (fun e out ev => iprop(
        ⌜e = .fall ∧ ev = f.events ∧ f.Constructed out ∧ A.held f out ∧
          V.live f.site cells.length out⌝ ∗ V.own f.site cells.length γ []))

def Destroy (p : Program) (V : View) (A : Attachment) : Prop :=
  ∀ (f : Fresh) γ n xs m k vs, A.held f m → V.live f.site n m →
    Rule γ p (.live (.destroy "" (.loc f.site.loc) :: k) vs m) m (V.own f.site n γ xs) k vs
      (fun e out ev => iprop(∃ cells : List Int,
        ⌜e = .fall ∧ ev = [] ∧ Destroyed f m out ∧ Physical n cells xs ∧
          Range out f.base n⌝ ∗ slice γ f.base f.gen cells))

structure Spec (p : Program) (V : View) (A : Attachment) : Prop extends Operations p V where
  construct : Construct p V A
  destroy : Destroy p V A

end Theseus.Library.Ring
