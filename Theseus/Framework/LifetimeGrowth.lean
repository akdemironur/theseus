import Theseus.Framework.LifetimeBoundary
import Theseus.Library.Added
import Theseus.Library.Reclaim

/-! Typed resources at the same live lifetime cuts. A change of dynamic
    ownership requires the indexed heap interpretation. Logical frame,
    physical support, exact endpoint and observed order remain distinct. -/
noncomputable section
namespace Theseus.Framework.LifetimeGrowth
open Logic Logic.Indexed Library LifetimeComposition RollbackTrace Iris Iris.BI
local bi (IProp CppGF)

structure IndexedCut (γ : GName) (p : Program) (o : Outside) (i j : Port)
    (P Q : Assertion) (w : Word) : Prop where
  path : Segment p i.state j.state w
  keep : Retained o i.mem j.mem
  change : heap γ i.mem ∗ P ⊢ |==> (heap γ j.mem ∗ Q)

variable {γ : GName} {p : Program} {o : Outside} {i j l : Port}
    {P Q R : Assertion} {u v w : Word} {m out : Memory}
    {d : Nat} {writes alive : Nat → Prop}

/-- Only previously allocated and untouched blocks may be assumed to
    carry live caller obligations. Protect the complete lexical suffix. -/
def outside (m : Memory) (writes : Nat → Prop) : Outside :=
  ⟨fun r => r < m.blocks.size ∧ ¬ writes r,m.scopes⟩

private theorem retained (scopes : out.scopes = m.scopes)
    (same : ∀ r, r < m.blocks.size → ¬ writes r → out.blocks[r]? = m.blocks[r]?) :
    Retained (outside m writes) m out :=
  ⟨List.suffix_refl _,scopes.symm ▸ List.suffix_refl _,fun r h => same r h.1 h.2⟩

theorem added (h : Added m out d writes alive) : Retained (outside m writes) m out :=
  retained h.scopes h.same

theorem reclaim (h : Reclaim m out d writes alive) : Retained (outside m writes) m out :=
  retained h.scopes h.same

theorem IndexedCut.frame (h : IndexedCut γ p o i j P Q w) (F : Assertion) :
    IndexedCut γ p o i j iprop(P ∗ F) iprop(Q ∗ F) w := by
  refine ⟨h.path,h.keep,?_⟩
  iintro ⟨W,A,F⟩
  imod h.change $$ [$W $A] with ⟨W,B⟩
  imodintro
  iframe

theorem IndexedCut.bind (left : IndexedCut γ p o i j P Q u)
    (right : IndexedCut γ p o j l Q R v) : IndexedCut γ p o i l P R (u ++ v) := by
  refine ⟨left.path.trans right.path,left.keep.thenKeep right.keep,?_⟩
  iintro H
  imod left.change $$ H with H
  iapply right.change $$ H

theorem IndexedCut.rule {post : Ensures} (h : IndexedCut γ p o i j P Q w)
    (next : Retained o i.mem j.mem → (Q ⊢ post j.exit j.mem w)) :
    Rule γ p i.state i.mem P j.code j.stack post := by
  refine Rule.lift h.path ?_
  iintro H
  imod h.change $$ H with ⟨W,A⟩
  imodintro
  ihave B := next h.keep $$ A
  iframe

theorem IndexedCut.complete {r : Outcome} (h : IndexedCut γ p o i j P Q w)
    (run : Walk p .all i.state v (.final r)) :
    Walk p .all i.state w j.state ∧ ∃ tail, v = w ++ tail ∧ Walk p .all j.state tail (.final r) :=
  h.path.factor run

theorem IndexedCut.live (h : IndexedCut γ p o i j P Q w) : Walk p .all i.state w j.state :=
  LifetimeComposition.progress h.path

end Theseus.Framework.LifetimeGrowth
