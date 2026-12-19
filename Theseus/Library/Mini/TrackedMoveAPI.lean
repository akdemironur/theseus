import Theseus.Library.Mini.TrackedAPI
import Theseus.Logic.Invocation

/-! Public moves over two independent tracked elements. A move preserves
both identities and both plan associations. Self assignment has one
resource, while a nonaliasing move consumes and restores two. -/
noncomputable section
namespace Theseus.Library.Mini.Tracked
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def changed (x : Item) (v : Int) : Item := ⟨x.root,v⟩

namespace Transfer

def writes (x y : Item) (j : Nat) := x.owns j ∨ y.owns j

def pair (v : View) (γ : GName) (q r : Plan) (x y : Item) :=
  iprop(v.own γ q x ∗ v.own γ r y)

def assigned (v : View) (γ : GName) (m : Memory) (q r : Plan) (x y : Item) : Ensures :=
  fun e out w =>
    iprop(⌜e = .value (.loc x.loc) ∧ w = [] ∧ Changes m out 1 (writes x y) ∧
      v.live (changed x y.value) out ∧ v.live (changed y 0) out⌝ ∗
      pair v γ q r (changed x y.value) (changed y 0))

def unchanged (v : View) (γ : GName) (m : Memory) (q : Plan) (x : Item) : Ensures :=
  fun e out w =>
    iprop(⌜e = .value (.loc x.loc) ∧ w = [] ∧ out = {m with blocks := Object.holes m.blocks 1} ∧ v.live x out⌝ ∗
      v.own γ q x)

structure Assignment (p : Program) (v : View) : Prop where
  assign : ∀ {γ m q r x y k vs}, v.live x m → v.live y m → (∀ j, x.owns j → ¬y.owns j) →
    Object.Ordinary k → m.blocks.size + 1 ≤ 2^31 →
    Invocation γ p trackedAssignName [.ptr x.loc,.loc y.loc] m (pair v γ q r x y)
      k vs (assigned v γ m q r x y)
  self : ∀ {γ m q x k vs}, v.live x m → Object.Ordinary k → m.blocks.size + 1 ≤ 2^31 →
    Invocation γ p trackedAssignName [.ptr x.loc,.loc x.loc] m (v.own γ q x)
      k vs (unchanged v γ m q x)

def target (m : Memory) (src : Item) : Item := ⟨m.blocks.size,src.value⟩

structure Constructed (m out : Memory) (x : Item) : Prop where
  scopes : out.scopes = m.enter.scopes
  extent : out.blocks.size = m.blocks.size+4
  retired : out.blocks[m.blocks.size+3]? = some none
  prior : ∀ j, j < m.blocks.size → ¬x.owns j → out.blocks[j]? = m.blocks[j]?
  apart : ∀ j, (target m x).owns j → ¬x.owns j

def constructed (v : View) (γ : GName) (m : Memory) (q : Plan) (x : Item) : Ensures :=
  fun e out w =>
    iprop(⌜e = .value (.ptr (target m x).loc) ∧ w = [] ∧ Constructed m out x ∧
      v.live (target m x) out ∧ v.live (changed x 0) out⌝ ∗
      pair v γ q q (target m x) (changed x 0))

def Constructor (p : Program) (v : View) : Prop :=
  ∀ {γ m q x e s t k vs}, v.live x m → m.blocks.size+4 ≤ 2^31 →
    Eval p e m.enter (.loc x.loc) m.enter →
    Rule γ p (.live (.eval (.newObj (⟨ptrTy,.prvalue,s⟩ : Info) none
      (some (.construct (⟨trackedTy,.prvalue,t⟩ : Info) trackedMoveName [e]))) :: k)
      vs m.enter) m.enter (v.own γ q x) k vs (constructed v γ m q x)

end Transfer
end Theseus.Library.Mini.Tracked
