import Theseus.Library.Queue.Contract
import Theseus.Library.Queue.Access

/-! The concrete view hides a circular buffer, its unused cells, and
the four member values. Storage tickets are retained independently of
the contents throughout the borrow. -/
noncomputable section
namespace Theseus.Library.Queue
open Circular Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

structure Live (s : Site) (n : Nat) (m : Memory) : Prop where
  layout : Layout m s
  range : Range m s.base n
  limit : n ≤ 2^30

def fieldOwn (γ : GName) (s : Site) (q : Buffer Int) (f : Field) :=
  cell γ (f.addr s) 0 f.ty .live (f.value s q)

def fields (γ : GName) (s : Site) (q : Buffer Int) := iprop(
  fieldOwn γ s q .data ∗ fieldOwn γ s q .capacity ∗
  fieldOwn γ s q .head ∗ fieldOwn γ s q .count)

def memberOwn (γ : GName) (s : Site) (f : Field) :=
  owner γ (f.addr s).block .member f.ty 1

def storage (γ : GName) (s : Site) := iprop(
  owner γ s.root .auto ty 1 ∗ memberOwn γ s .data ∗ memberOwn γ s .capacity ∗
  memberOwn γ s .head ∗ memberOwn γ s .count)

def representation (s : Site) (g n : Nat) (γ : GName) (xs : List Int) := iprop(
  ∃ q : Buffer Int, ⌜Represents q n xs⌝ ∗ fields γ s q ∗
    slice γ s.base g q.cells ∗ storage γ s)

variable {s : Site} {m out : Memory} {q : Buffer Int} {n g : Nat} {γ : GName}

theorem Layout.transport (l : Layout m s)
    (same : ∀ j, s.ownsBlock j → out.blocks[j]? = m.blocks[j]?) : Layout out s := by
  refine ⟨l.borrowed, (same _ ⟨Nat.le_refl _,by omega⟩).trans l.header,?_⟩
  intro f
  obtain ⟨v,hv⟩ := l.members f
  exact ⟨v,(same _ ⟨Nat.le_of_lt (f.address s).1,(f.address s).2⟩).trans hv⟩

theorem Live.preserve (l : Live s n m)
    (same : ∀ j, s.ownsBlock j ∨ j = s.base.block → out.blocks[j]? = m.blocks[j]?)
    (rt : out.constantFloor = none) : Live s n out := by
  obtain ⟨b,hb,rest⟩ := l.range.allocated
  exact ⟨l.layout.transport (fun j h => same j (.inl h)),
    ⟨l.range.nz,⟨b,(same _ (.inr rfl)).trans hb,rest⟩,rt⟩,l.limit⟩

theorem Live.frame {d : Nat} {W : Nat → Prop} (l : Live s n m) (step : Changes m out d W)
    (apart : ∀ j, s.ownsBlock j → ¬W j) : Live s n out :=
  ⟨l.layout.transport (fun j h =>
    step.same j (Nat.lt_of_le_of_lt h.2 l.layout.bound) (apart j h)),step.range l.range,l.limit⟩

def concrete : View where
  live := Live
  own := representation
  address h := h.layout.address
  active h := ⟨_,h.layout.header,rfl⟩
  range h := h.range
  borrowed h := h.layout.borrowed
  bound h := h.layout.bound
  preserve := Live.preserve
  frame := Live.frame

theorem fields.ready (layout : Layout m s) :
    heap γ m ∗ fields γ s q ⊢ ⌜Ready m s q⌝ := by
  unfold fields fieldOwn
  iintro ⟨W,D,C,H,N⟩
  ihave %d := Indexed.agreement $$ [$W $D]
  ihave %c := Indexed.agreement $$ [$W $C]
  ihave %h := Indexed.agreement $$ [$W $H]
  ihave %n := Indexed.agreement $$ [$W $N]
  ipureintro
  apply Ready.of_layout layout
  intro f
  cases f
  · exact d
  · exact c
  · exact h
  · exact n

theorem representation.exclusive {g' n' : Nat} {xs ys : List Int} :
    representation s g n γ xs ∗ representation s g' n' γ ys ⊢ False := by
  unfold representation storage
  iintro ⟨⟨%_,-,-,-,O,-⟩,⟨%_,-,-,-,P,-⟩⟩
  iapply owner_exclusive $$ [$O $P]

theorem representation.disjoint {t : Site} {g' n' i j : Nat} {xs ys : List Int}
    (hi : i < n) (hj : j < n') :
    representation s g n γ xs ∗ representation t g' n' γ ys ⊢
      ⌜advance s.base i ≠ advance t.base j⌝ := by
  unfold representation
  iintro ⟨⟨%b,%hb,-,H,-⟩,⟨%c,%hc,-,K,-⟩⟩
  rw [← hb.extent] at hi
  rw [← hc.extent] at hj
  iapply slice.disjoint hi hj $$ [$H $K]

end Theseus.Library.Queue
