import Theseus.Library.Mini.Allocation
import Theseus.Library.Mini.Links

open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library.Dynamic
open Theseus.Library.Dynamic.PointerArray Theseus.Library.Mini

-- The private constructor and exact access expression are from the header.
example : program.funcs.find? (·.name == tableCtorName) = some Source.tableCtor :=
  Source.table_def linked

example : program.funcs.find? (·.name == atName) = some Source.access :=
  Source.access_def linked

-- The doubling computation stays in signed int, including when clamped.
example : grow 0 = 1 ∧ grow (limit-1) = limit ∧ grow 24 = 48 := by decide
example : Fits (2*((limit-1 : Nat) : Int)) := (grow_fits (by decide : limit-1 < limit)).1

variable {m : Memory} {j cap : Nat} {b : Block} {xs : List Item} {x : Item}
example : Backing m 0 [] 0 := .zero
example (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none) :
    LiveTable (install m (empty trackedTy limit)) m.blocks.size (empty trackedTy limit) [] limit :=
  .fresh nz rt (by decide) (Nat.le_refl _)

-- Spare pointers are readable as null. They do not designate an extra item.
example (h : LiveTable m j b xs cap) (room : xs.length < cap) (nz : x.root ≠ 0) :
    m.load (.loc ⟨j,xs.length⟩) = .ok (.ptr .null) ∧
    m.load (.loc ⟨j,xs.length⟩) ≠ .ok (.ptr x.loc) := by
  have load := (h.table.slot _ _ (slots_spare (Nat.le_refl _) room)).load (by intro e; cases e)
  exact ⟨load, fun eq => nz (congrArg Addr.block
    (Value.ptr.inj (Except.ok.inj (eq.symm.trans load))))⟩

example (h : LiveTable m j b (xs ++ [x]) cap) :
    (put m ⟨j,xs.length⟩ b (.ptr .null)).load (.loc ⟨j,xs.length⟩) = .ok (.ptr .null) := by
  have room : xs.length + 1 ≤ cap := by simpa using h.space
  exact (h.pop.table.slot _ _ (slots_spare (Nat.le_refl _) room)).load (by intro e; cases e)

-- A view from an old, disjoint prefix cannot designate a new element.
example (old : x ∈ xs) (other : List Item) (separate : apart xs other) :
    x.loc ∉ other.map Item.loc := separate.invalidated old

open Iris Iris.BI
local bi (IProp CppGF)

-- The array delete rule needs the owner too, even if the caller has all
-- the pointer cells. This refutation also covers the empty live prefix.
example (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none) :
    ¬ ∀ γ, iprop(heap γ (install m (empty trackedTy cap)) ∗ spare γ m.blocks.size 0 cap ⊢
      |==> heap γ (released (install m (empty trackedTy cap)) m.blocks.size)) :=
  borrow_only nz rt trackedTy cap
