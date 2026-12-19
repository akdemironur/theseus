import Theseus.Library.Ring.Contract

/-! Non-const iterator interface. Both movement and access are indexed
by the current logical sequence. The element ticket must be returned to
recover the span before changing that sequence. -/
noncomputable section
namespace Theseus.Library.Ring
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def derefName :=
  "_ZNK6nonstd14ring_span_lite6detail13ring_iteratorINS0_9ring_spanIiNS0_14default_popperIiEELb0EEELb0EEdeEv"

structure IteratorSite where
  loc : Addr
  index : Addr
  parent : Addr
  indexGen : Nat
  parentGen : Nat

inductive Direction
  | forward
  | backward

namespace Direction

def name : Direction → String
  | .forward =>
    "_ZN6nonstd14ring_span_lite6detail13ring_iteratorINS0_9ring_spanIiNS0_14default_popperIiEELb0EEELb0EEppEv"
  | .backward =>
    "_ZN6nonstd14ring_span_lite6detail13ring_iteratorINS0_9ring_spanIiNS0_14default_popperIiEELb0EEELb0EEmmEv"

def next (j : Nat) : Direction → Nat
  | .forward => j+1
  | .backward => j-1

def allowed (j count : Nat) : Direction → Prop
  | .forward => j < count
  | .backward => 0 < j ∧ j ≤ count

end Direction

def equalName :=
  "_ZNK6nonstd14ring_span_lite6detail13ring_iteratorINS0_9ring_spanIiNS0_14default_popperIiEELb0EEELb0EEeqILb0EEEbRKNS2_IS6_XT_EEE"
def unequalName :=
  "_ZNK6nonstd14ring_span_lite6detail13ring_iteratorINS0_9ring_spanIiNS0_14default_popperIiEELb0EEELb0EEneILb0EEEbRKNS2_IS6_XT_EEE"

def derefEvents (m : Memory) : Logic.Word := [.adopted ⟨⟨m.blocks.size+6,0⟩,0,""⟩]

structure IteratorView where
  live : IteratorSite → Memory → Prop
  own : IteratorSite → GName → Addr → Nat → Assertion
  address : ∀ {it m}, live it m → m.address (.loc it.loc) = .ok (.ptr it.loc)
  stable : ∀ {it m out d W}, live it m → Changes m out d W → live it out

def View.loan (V : View) (s : Site) (n : Nat) (γ : GName) (xs : List Int)
    (d : Addr) (x : Int) := iprop(
  integer γ d s.gen x ∗ (integer γ d s.gen x -∗ V.own s n γ xs))

theorem View.restore {V : View} {s : Site} {n : Nat} {γ : GName} {xs : List Int}
    {d : Addr} {x : Int} : V.loan s n γ xs d x ⊢ V.own s n γ xs := by
  unfold loan
  iintro ⟨T,K⟩
  iapply K $$ T

def Dereference (p : Program) (V : View) (I : IteratorView) : Prop :=
  ∀ s n xs it j x γ m k vs, V.live s n m → I.live it m → xs[j]? = some x →
    Object.Ordinary k → m.blocks.size + 10 ≤ 2^31 →
    Invocation γ p derefName [.ptr it.loc] m iprop(V.own s n γ xs ∗ I.own it γ s.loc j)
      k vs (fun e out ev => iprop(∃ d : Addr, ⌜e = .value (.loc d) ∧ ev = derefEvents m ∧
        V.live s n out ∧ I.live it out ∧ Changes m out 10 (fun _ => False) ∧
        ∃ t, t < n ∧ d = advance s.base t⌝ ∗ V.loan s n γ xs d x ∗ I.own it γ s.loc j))

def Move (p : Program) (V : View) (I : IteratorView) (dir : Direction) : Prop :=
  ∀ s n xs it j γ m k vs, V.live s n m → I.live it m → dir.allowed j xs.length →
    Object.Ordinary k → m.blocks.size + 1 ≤ 2^31 →
    Invocation γ p dir.name [.ptr it.loc] m iprop(V.own s n γ xs ∗ I.own it γ s.loc j)
      k vs (fun e out ev => iprop(⌜e = .value (.loc it.loc) ∧ ev = [] ∧
        V.live s n out ∧ I.live it out ∧ Changes m out 1 (· = it.index.block)⌝ ∗
        V.own s n γ xs ∗ I.own it γ s.loc (dir.next j)))

inductive Comparison
  | equal
  | unequal

def Comparison.name : Comparison → String
  | .equal => equalName
  | .unequal => unequalName

def Comparison.cost : Comparison → Nat
  | .equal => 1
  | .unequal => 2

def Comparison.answer (j t : Nat) : Comparison → Value
  | .equal => boolean (j == t)
  | .unequal => boolean (j != t)

def Compare (p : Program) (V : View) (I : IteratorView) (cmp : Comparison) : Prop :=
  ∀ s n it other j t γ m k vs, V.live s n m → I.live it m → I.live other m →
    Object.Ordinary k → m.blocks.size + cmp.cost ≤ 2^31 →
    Invocation γ p cmp.name [.ptr it.loc,.loc other.loc] m
      iprop(I.own it γ s.loc j ∗ I.own other γ s.loc t) k vs
      (fun e out ev => iprop(⌜e = .value (cmp.answer j t) ∧ ev = [] ∧ V.live s n out ∧
        I.live it out ∧ I.live other out ∧ Changes m out cmp.cost (fun _ => False)⌝ ∗
        I.own it γ s.loc j ∗ I.own other γ s.loc t))

structure IteratorOps (p : Program) (V : View) (I : IteratorView) : Prop where
  deref : Dereference p V I
  move : ∀ dir, Move p V I dir
  compare : ∀ cmp, Compare p V I cmp

end Theseus.Library.Ring
