import Theseus.Logic.Hoare
import Theseus.Logic.ManySpec

/-! Public function contracts. No body proof or execution witness is
imported. The store equalities describe only the caller-visible change,
including fresh tombstones, and leave the rest of Memory arbitrary. -/
noncomputable section
namespace Theseus.Logic
open Iris Iris.BI
local bi (IProp CppGF)

def intPost (γ : GName) (a : Addr) (g : Nat) (z : Int) (after : Memory → Prop) :
    Ensures := fun e out v => iprop(
  ⌜e = .value (.num z) ∧ after out ∧ v = []⌝ ∗ point γ a g z)

def BumpSpec (p : Program) : Prop :=
  ∀ γ i k vs m a g n, Fits n → n < 2147483647 →
    Call γ p i "_Z4bumpRi" [0] (.loc a :: vs) m (point γ a g n) k vs
      (intPost γ a g (n+1) (fun out => ∃ b, HasInt m a b n ∧ out = putInt m a b (n+1)))

def Canonical (m : Memory) (a : Addr) (n : Int) : Prop :=
  ∀ b, HasInt m a b n → b.cells = (∅ : _root_.Std.TreeMap Nat Value).insert 0 (.num n)

/-- A direct unary reference call whose return value is the updated
referent. Quantification over the continuation allows disjoint framing. -/
def RefEffect (p : Program) (fn : String) (n z : Int) : Prop :=
  ∀ γ i k vs m a g,
    Call γ p i fn [0] (.loc a :: vs) m (point γ a g n) k vs
      (intPost γ a g z (fun out => ∃ b, HasInt m a b n ∧ out = putInt m a b z))

theorem BumpSpec.applyAt {p : Program} (h : BumpSpec p) {n : Int}
    (fits : Fits n) (room : n < 2147483647) :
    RefEffect p "_Z4bumpRi" n (n+1) :=
  fun γ i k vs m a g => h γ i k vs m a g n fits room

/-- A direct call with a reference and a private copy of an integer.
The parameter block is expired in the caller's postcondition. -/
def CountEffect (p : Program) (fn : String) (n count z : Int) : Prop :=
  ∀ γ i order args k vs (m : Memory) a g,
    gather order args = ([.loc a,.num count],vs) →
    Canonical m a n → m.blocks.size < 2^31 →
    Call γ p i fn order args m (point γ a g n) k vs
      (intPost γ a g z (fun out => ∃ b, HasInt m a b n ∧ out = manyOut m a b z))

def ManySpec (p : Program) : Prop :=
  ∀ n count, Fits n → 0 ≤ count → count ≤ 2147483647 → Fits (n+count) →
    CountEffect p "_Z9bump_manyRii" n count (n+count)

theorem HasInt.unique {a : Addr} {m : Memory} {b b' : Block} {n z : Int}
    (h : HasInt m a b n) (h' : HasInt m a b' z) : b = b' :=
  Option.some.inj (Option.some.inj (h.present.symm.trans h'.present))

theorem HasInt.canonical {a : Addr} {m : Memory} {b : Block} {n : Int}
    (h : HasInt m a b n) (hc : b.cells = (∅ : _root_.Std.TreeMap Nat Value).insert 0 (.num n)) :
    Canonical m a n := by
  intro b' h'
  rwa [h'.unique h]

/-- The generic frame rule adds the client's own resource to *all* exits. -/
theorem call_frame {γ : GName} {p : Program} {i : Info} {name : String} {order : List Nat}
    {args vs : Stack} {m : Memory} {P : Assertion} {k : Code} {Q : Ensures}
    (proof : Call γ p i name order args m P k vs Q) (R : Assertion) :
    Call γ p i name order args m iprop(P ∗ R) k vs (fun e out v => iprop(Q e out v ∗ R)) :=
  Triple.frame proof R

end Theseus.Logic
