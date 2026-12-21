import Theseus.Library.Unique.Target
import Theseus.Library.Unique.Asset
import Theseus.Logic.Invocation
import Theseus.Logic.Changes

/-! Public OwnerCell contracts. A site indexes the already allocated
    root and member. The provider chooses its representation and tickets.
    An empty owner has no pointee. A nonempty one holds the allocation
    and its integer, which may be borrowed and must be returned. -/
noncomputable section
namespace Owner
open Theseus Theseus.Library Theseus.Logic Theseus.Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

structure View where
  supports : Memory → Unique.Site → Unique.Point → Prop
  own : GName → Unique.Site → Unique.Holding → Assertion
  borrow : ∀ γ s j x, iprop(own γ s (some (j,x)) ⊢ integer γ ⟨j,0⟩ 0 x ∗
    ∀ y : Int, integer γ ⟨j,0⟩ 0 y -∗ own γ s (some (j,y)))

structure Names where
  transfer : String
  get : String
  reset : String
  destroy : String

def moves (x y : Unique.Holding) := x.isSome && y.isNone
def source (x y : Unique.Holding) := if moves x y then none else x
def destination (x y : Unique.Holding) := if moves x y then x else y

def moved (V : View) (γ : GName) (m : Memory) (s d : Unique.Site) (x y : Unique.Holding) :
    Ensures :=
  fun e out w => iprop(⌜e = .value (boolean (moves x y)) ∧ w = [] ∧
    V.supports out s (Unique.targetOf (source x y)) ∧
    V.supports out d (Unique.targetOf (destination x y)) ∧
    Changes m out 1 (fun j => moves x y = true ∧ (j = s.member ∨ j = d.member))⌝ ∗
    V.own γ s (source x y) ∗ V.own γ d (destination x y))

/-- The reference argument designates the destination itself. The
    callee borrows both cells and returns both after the operation. -/
def Transfer (p : Program) (name : String) (V : View) : Prop :=
  ∀ γ m s d x y k vs, s.root ≠ d.root → V.supports m s (Unique.targetOf x) →
    V.supports m d (Unique.targetOf y) → m.blocks[0]? = some none →
    Object.Ordinary k → m.blocks.size + 1 ≤ 2^31 →
    Invocation γ p name [.ptr s.loc,.loc d.loc] m iprop(V.own γ s x ∗ V.own γ d y)
      k vs (moved V γ m s d x y)

def kept (V : View) (γ : GName) (m : Memory) (s : Unique.Site) (x : Unique.Holding)
    (v : Value) : Ensures :=
  fun e out w => iprop(⌜e = .value v ∧ w = [] ∧ out = {m with blocks := Object.holes m.blocks 1} ∧
    V.supports out s (Unique.targetOf x) ∧ Changes m out 1 (fun _ => False)⌝ ∗ V.own γ s x)

/-- An alias requires only the single owner's resources. The first
    comparison suffices even if no null comparison is justified. -/
def Self (p : Program) (name : String) (V : View) : Prop :=
  ∀ γ m s x k vs, V.supports m s (Unique.targetOf x) → Object.Ordinary k →
    m.blocks.size + 1 ≤ 2^31 → Invocation γ p name [.ptr s.loc,.loc s.loc] m
      (V.own γ s x) k vs (kept V γ m s x (boolean false))

def Get (p : Program) (name : String) (V : View) : Prop :=
  ∀ γ m s x k vs, V.supports m s (Unique.targetOf x) → Object.Ordinary k →
    m.blocks.size + 1 ≤ 2^31 → Invocation γ p name [.ptr s.loc] m
      (V.own γ s x) k vs (kept V γ m s x (Unique.ptr (Unique.targetOf x)))

def resetCost (y : Unique.Holding) := if y.isNone then 7 else 2

def resetEvents (drop : String) (m : Memory) (y : Unique.Holding) : Word :=
  if y.isNone then [.entered ⟨⟨m.blocks.size+2,0⟩,0,drop⟩] else []

def Reset (p : Program) (name drop : String) (V : View) : Prop :=
  ∀ γ m s x y k vs, V.supports m s (Unique.targetOf x) →
    Unique.Target m (Unique.targetOf y) → (y ≠ none → m.blocks[0]? = some none) →
    Object.Ordinary k → m.blocks.size + resetCost y ≤ 2^31 →
    Invocation γ p name [.ptr s.loc,Unique.ptr (Unique.targetOf y)] m
      iprop(V.own γ s x ∗ Unique.asset γ y) k vs
      (fun e out ev => iprop(⌜e = .value .unit ∧ ev = resetEvents drop m y ∧
        V.supports out s (Unique.targetOf y) ∧
        Unique.Post m out (resetCost y) (· = s.member) (Unique.targetOf x)⌝ ∗ V.own γ s y))

def Destroy (p : Program) (drop : String) (V : View) : Prop :=
  ∀ γ m s x k vs, V.supports m s (Unique.targetOf x) → m.blocks.size + 1 ≤ 2^31 →
    Rule γ p (.live (.destroy drop (.loc s.loc) :: k) vs m)
      m (V.own γ s x) k vs
      (fun e out ev => iprop(⌜e = .fall ∧ ev = [.entered ⟨s.loc,0,drop⟩] ∧
        Unique.Destroyed s (Unique.targetOf x) m out⌝))

structure Spec (p : Program) (names : Names) (V : View) : Prop where
  transfer : Transfer p names.transfer V
  self : Self p names.transfer V
  get : Get p names.get V
  reset : Reset p names.reset names.destroy V
  destroy : Destroy p names.destroy V

end Owner
