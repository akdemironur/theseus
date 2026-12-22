import Theseus.Library.IntList.ClientPop
import Theseus.Library.IntList.View
import Theseus.Logic.Changes

/-! Public loan, discharge and continuation. The caller sees neither the
checksum algorithm nor the concrete implementation of the split. -/
noncomputable section
namespace Theseus.Tests.SumClient
open Library Library.IntList Library.IntList.Caller Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

abbrev Split := GName → Site → List Node → List Node → Assertion

def key := "_Z16reverse_checksumRP11IntListNode"
def sum (all : List Node) :=
  let n := (all.length : Int)
  n * (n+1) / 2

def Loan (p : Program) (split : Split) := ∀ {γ : GName} {s : Site} {xs ys : List Node}
    {m : Memory} {k : Code} {vs : Stack}, concrete.live m s (xs ++ ys) →
    (xs ++ ys).length ≤ 65535 → m.blocks.size + (3+(xs ++ ys).length) ≤ 2^31 →
    Object.Ordinary k → Invocation γ p key [.loc s.field] m
      (representation γ s (xs ++ ys)) k vs (fun ex out ev => iprop(
        ⌜ex = .value (.num (sum (xs ++ ys))) ∧ ev = [] ∧
          Changes m out (3+(xs ++ ys).length) (footprint s (xs ++ ys)) ∧
          concrete.live out s (xs ++ ys).reverse⌝ ∗ split γ s xs ys))

def Open (split : Split) := ∀ γ s (x y : Node),
  iprop(split γ s [x] [y] ⊢ tickets γ (container s y.loc) ∗
    tickets γ (node y x.loc) ∗ tickets γ (node x .null))

variable {γ : GName} {s t : Site} {xs ys : List Node} {m out : Memory} {j : Nat}
  {x y : Node} {split : Split}

theorem join (release : Open split) :
    split γ s [x] [y] ⊢ representation γ s [y,x] := by
  refine BIBase.Entails.trans (release γ s x y) ?_
  simp only [representation,chain,top]
  iintro ⟨C,H,T⟩
  iframe

theorem restore (c : Pair concrete m j s t xs ys) (live : concrete.live out s xs.reverse)
    (e : Changes m out (3+xs.length) (footprint s xs)) :
    Pair concrete out j s t xs.reverse ys := by
  have rev : footprint s xs.reverse = footprint s xs := by
    funext i
    simp only [footprint,inside_reverse]
  have right := concrete.frame c.right (out := out)
    (fun i mem => e.same i (concrete.bound c.right mem) (c.swap.separate i mem))
    (e.dead 0 (concrete.guard c.right)) (e.runtime (concrete.runtime c.right))
  refine ⟨live,right,by rw [rev]; exact c.separate,by rw [rev]; exact c.outside,c.other,
    by rw [e.size]; exact Nat.lt_add_right _ c.bound,?_⟩
  intro i b present
  rw [rev]
  by_cases lt : i < m.blocks.size
  · by_cases hit : footprint s xs i
    · exact .inl hit
    rw [e.same i lt hit] at present
    exact c.cover i b present
  rw [e.retired i (Nat.le_of_not_lt lt) (Array.getElem?_eq_some_iff.mp present).choose] at present
  cases present

end Theseus.Tests.SumClient
