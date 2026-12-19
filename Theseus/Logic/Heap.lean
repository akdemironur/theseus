import Iris.Instances.Lib.GhostMap
import Iris.Std.HeapInstances
import Theseus.Logic.Int

noncomputable section
namespace Theseus.Logic
open Iris Iris.BI Iris.Std
local stepindex Nat

abbrev Map := fun V => _root_.Std.ExtTreeMap Nat V compare
abbrev Cells := Map (Nat × Int)
def CppGF : BundledGFunctors.{0,0,0} := fun _ =>
  ⟨constOF (HeapView Nat (Agree (DiscreteO (Nat × Int))) Map)⟩

instance : GhostMapG CppGF Nat (Nat × Int) Map where
  elem := { τ := 0, transp := by unfold CppGF; rfl }

abbrev Assertion := IProp CppGF
local bi (IProp CppGF)

/-- The model tracks the submap of exclusive integer permissions
currently issued. Other blocks can include uninitialized objects,
parameters, receivers, pending cleanup and tombstones. -/
def Models (m : Memory) (σ : Cells) : Prop :=
  ∀ j g n, PartialMap.get? σ j = some (g,n) →
    ∃ b, HasInt m ⟨j,0⟩ b n ∧ b.generation = g

def world (γ : GName) (m : Memory) : Assertion := iprop(
  ∃ σ : Cells, ⌜Models m σ⌝ ∗ (γ ↪●MAP σ))

def point (γ : GName) (a : Addr) (g : Nat) (n : Int) : Assertion := iprop(
  ⌜a.index = 0⌝ ∗ (γ ↪◯MAP[a.block] (g,n)))

theorem exclusive (γ : GName) (a : Addr) (g g' : Nat) (n n' : Int) :
    point γ a g n ∗ point γ a g' n' ⊢ False := by
  unfold point
  iintro ⟨⟨-, H⟩, -, G⟩
  ihave %hne := ghost_map_elem_ne $$ H G
  exact (hne rfl).elim

theorem allocate (m : Memory) : ⊢ |==> ∃ γ, world γ m := by
  imod ghost_map_alloc_empty (K := Nat) (V := Nat × Int) (H := Map)
    (GF := CppGF) with ⟨%γ, H⟩
  imodintro
  iexists γ
  unfold world
  iexists (∅ : Cells)
  iframe
  ipureintro
  intro j g n h
  rw [LawfulPartialMap.get?_empty] at h
  contradiction

theorem agreement (γ : GName) (m : Memory) (a : Addr) (g : Nat) (n : Int) :
    world γ m ∗ point γ a g n ⊢ ⌜∃ b, HasInt m a b n ∧ b.generation = g⌝ := by
  unfold world point
  iintro ⟨⟨%σ, %models, H⟩, %idx, G⟩
  ihave %hv := ghost_map_lookup $$ H G
  ipureintro
  cases a
  subst_vars
  exact models _ _ _ hv

open LawfulPartialMap

variable {γ : GName} {m m' : Memory} {a : Addr} {b : Block} {n : Int} {g : Nat}

/-- The initial interpretation and a disjoint change of footprint
need only preserve the currently usable integer slots. -/
def Preserves (m m' : Memory) (a : Addr) : Prop :=
  ∀ j b n, a.block ≠ j → HasInt m ⟨j,0⟩ b n → HasInt m' ⟨j,0⟩ b n

theorem HasInt.transport (h : HasInt m a b n)
    (same : m'.blocks[a.block]? = m.blocks[a.block]?) (runtime : m'.constantFloor = none) :
    HasInt m' a b n :=
  ⟨h.nz,h.idx,same.trans h.present,h.ty,h.size,h.live,h.scalar,h.cells,runtime⟩

/-- Carry every issued permission through a change outside live scalar cells. -/
theorem world.transport {m out : Memory} {γ : GName}
    (tr : ∀ j b n, HasInt m ⟨j,0⟩ b n → HasInt out ⟨j,0⟩ b n) :
    world γ m ⊢ world γ out := by
  unfold world
  iintro ⟨%σ,%models,H⟩
  iexists σ
  iframe
  ipureintro
  intro j g n eq
  obtain ⟨b,ok,rfl⟩ := models j g n eq
  exact ⟨b,tr _ _ _ ok,rfl⟩

theorem Models.replace {σ : Cells} (h : Models m σ) (pres : Preserves m m' a)
    (live : HasInt m' a b n) :
    Models m' (Iris.Std.insert σ a.block (b.generation,n)) := by
  intro j g z hv
  by_cases eq : a.block = j
  · rw [get?_insert_eq eq] at hv
    cases Option.some.inj hv
    have same : (⟨j,0⟩ : Addr) = a := by rw [← eq, ← live.idx]
    rw [same]
    exact ⟨b,live,rfl⟩
  · rw [get?_insert_ne eq] at hv
    obtain ⟨block,ok,gen⟩ := h _ _ _ hv
    exact ⟨block,pres j block z eq ok, gen⟩

theorem fresh_point (h : HasInt m' a b n) (new : m.blocks[a.block]? = none)
    (pres : Preserves m m' a) :
    world γ m ⊢ |==> (world γ m' ∗ point γ a b.generation n) := by
  unfold world point
  iintro ⟨%σ,%models,H⟩
  have empty : PartialMap.get? σ a.block = none := by
    cases eq : PartialMap.get? σ a.block with
    | none => rfl
    | some val =>
      obtain ⟨g,z⟩ := val
      obtain ⟨c,hc,_⟩ := models _ _ _ eq
      exact (by have := hc.present; simp [new] at this)
  imod ghost_map_insert a.block (b.generation,n) empty $$ H with ⟨H,F⟩
  imodintro
  isplitl [H]
  · iexists (Iris.Std.insert σ a.block (b.generation,n))
    iframe
    ipureintro; exact models.replace pres h
  · iframe; ipureintro; exact h.idx

theorem change_point {b' : Block} {z : Int} (next : HasInt m' a b' z)
    (pres : Preserves m m' a) :
    world γ m ∗ point γ a g n ⊢ |==> (world γ m' ∗ point γ a b'.generation z) := by
  unfold world point
  iintro ⟨⟨%σ,%models,H⟩,%idx,F⟩
  imod ghost_map_update (b'.generation,z) $$ H F with ⟨H,F⟩
  imodintro
  isplitl [H]
  · iexists (Iris.Std.insert σ a.block (b'.generation,z))
    iframe
    ipureintro; exact models.replace pres next
  · iframe; ipureintro; exact idx

theorem write_point (h : HasInt m a b n) (z : Int) :
    world γ m ∗ point γ a b.generation n ⊢
      |==> (world γ (putInt m a b z) ∗ point γ a b.generation z) := by
  apply change_point (h.put z)
  intro j c y ne hy
  exact hy.transport (by simp [putInt, ne]) h.runtime

theorem end_point (_dead : m'.blocks[a.block]? = some none) (pres : Preserves m m' a) :
    world γ m ∗ point γ a g n ⊢ |==> world γ m' := by
  unfold world point
  iintro ⟨⟨%σ,%models,H⟩,-,F⟩
  imod ghost_map_delete $$ H F with H
  imodintro
  iexists (PartialMap.delete σ a.block)
  iframe
  ipureintro
  intro j g' z hv
  by_cases eq : a.block = j
  · rw [get?_delete_eq eq] at hv
    contradiction
  · rw [get?_delete_ne eq] at hv
    obtain ⟨block,ok,gen⟩ := models _ _ _ hv
    exact ⟨block,pres j block z eq ok,gen⟩

theorem stale (dead : m.blocks[a.block]? = some none) :
    world γ m ∗ point γ a g n ⊢ False := by
  refine (agreement γ m a g n).trans ?_
  iintro %bad
  obtain ⟨_,ok,_⟩ := bad
  have he := ok.present
  rw [dead] at he
  cases he

end Theseus.Logic
