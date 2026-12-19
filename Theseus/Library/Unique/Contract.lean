import Theseus.Library.Unique.Target
import Theseus.Library.Unique.Asset
import Theseus.Logic.Invocation

/-! A client separates ownership of a handle from its current pointee.
The representation of the class and the source definitions are private
to the implementation. A reset consumes a separately held asset. -/
noncomputable section
namespace Theseus.Library.Unique
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

structure View where
  live : Memory → Site → Prop
  hold : GName → Site → Point → Assertion
  address : ∀ {m s}, live m s → m.address (.loc s.loc) = .ok (.ptr s.loc)
  bound : ∀ {m s}, live m s → s.member < m.blocks.size ∧ s.root < s.member
  present : ∀ {m s j}, live m s → s.ownsBlock j → ∃ b, m.blocks[j]? = some (some b)
  active : ∀ {m s}, live m s → ∃ b, m.blocks[s.root]? = some (some b) ∧ b.phase = .live
  distinct : ∀ {γ s d q r}, hold γ s q ∗ hold γ d r ⊢ ⌜s.root ≠ d.root⌝
  frame : ∀ {m out s}, live m s → (∀ j, s.ownsBlock j → out.blocks[j]? = m.blocks[j]?) →
    live out s
  outside : ∀ {m s j}, live m s → Target m (some j) → ¬s.ownsBlock j
  separate : ∀ {m s d j}, live m s → live m d → s.root ≠ d.root →
    s.ownsBlock j → d.ownsBlock j → False

def View.own (V : View) (γ : GName) (s : Site) (h : Holding) :=
  iprop(V.hold γ s (targetOf h) ∗ asset γ h)

def View.valid (V : View) (m : Memory) (s : Site) (h : Holding) :=
  V.live m s ∧ Target m (targetOf h)

theorem View.borrow (V : View) (γ : GName) (s : Site) (j : Nat) (x : Int) :
    V.own γ s (some (j,x)) ⊢ V.hold γ s (some j) ∗ integer γ ⟨j,0⟩ 0 x ∗
      ∀ y : Int, V.hold γ s (some j) -∗ integer γ ⟨j,0⟩ 0 y -∗ V.own γ s (some (j,y)) := by
  simp only [View.own,targetOf,Option.map_some]
  iintro ⟨H,A⟩
  ihave ⟨X,K⟩ := asset.borrow $$ A
  iframe H X
  iintro %w G Y
  iframe G
  iapply K $$ %w Y

def observed (V : View) (γ : GName) (m : Memory) (s : Site) (q : Point) : Ensures :=
  fun e out ev => iprop(⌜e = .value (ptr q) ∧ ev = [] ∧ V.live out s ∧ Target out q ∧
    Post m out 1 (fun _ => False) none⌝ ∗ V.hold γ s q)

def released (V : View) (γ : GName) (m : Memory) (s : Site) (h : Holding) : Ensures :=
  fun e out ev => iprop(⌜e = .value (ptr (targetOf h)) ∧ ev = [] ∧ V.live out s ∧
    Target out (targetOf h) ∧ Post m out 2 (· = s.member) none⌝ ∗
    V.own γ s none ∗ asset γ h)

def replaced (V : View) (γ : GName) (m : Memory) (s : Site) (h new : Holding) : Ensures :=
  fun e out ev => iprop(⌜e = .value .unit ∧ ev = [] ∧ V.valid out s new ∧
    Post m out 2 (· = s.member) (targetOf h)⌝ ∗ V.own γ s new)

def Get (p : Program) (V : View) : Prop :=
  ∀ γ m s q k vs, Object.Ordinary k → V.live m s → Target m q → m.blocks.size + 1 ≤ 2^31 →
    Invocation γ p getName [.ptr s.loc] m (V.hold γ s q) k vs (observed V γ m s q)

def Release (p : Program) (V : View) : Prop :=
  ∀ γ m s h k vs, Object.Ordinary k → V.valid m s h → m.blocks.size + 2 ≤ 2^31 →
    Invocation γ p releaseName [.ptr s.loc] m (V.own γ s h) k vs (released V γ m s h)

def Reset (p : Program) (V : View) : Prop :=
  ∀ γ m s h new k vs, Object.Ordinary k → V.valid m s h → Target m (targetOf new) →
    m.blocks.size + 2 ≤ 2^31 →
    Invocation γ p resetName [.ptr s.loc,ptr (targetOf new)] m
      iprop(V.own γ s h ∗ asset γ new) k vs (replaced V γ m s h new)

end Theseus.Library.Unique
