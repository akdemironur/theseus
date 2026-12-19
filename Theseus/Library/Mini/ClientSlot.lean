import Theseus.Library.Mini.ClientObserve
import Theseus.Logic.Transfer

/-! Reserve a pointer local before the initializer's method call. The
initializer frames the pending allocation and returns the value used
to start its lifetime. No permission to the referent is created. -/
noncomputable section
namespace Theseus.Library.Mini.Caller
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

namespace Saved
variable {c : Views} {g : File} {d : Owners} {q : State} {m u : Memory} {x : Item}
  {γ : GName} {p : Program} {ptr : Saved} {id : String}

def destination (g : File) (d : Owners) (r : Plan) (m : Memory) (x : Item) : Memory :=
  ⟨m.blocks.push (some (pending g.keep)),[d.named g r (some ⟨m.blocks.size,x.loc⟩),{}]⟩

def held (j : Nat) : Batch :=
  [(ownerKey j,.owner .auto ptrTy 1),(cellKey ⟨j,0⟩,.cell 0 ptrTy .reserved .uninit)]

theorem held_keys {k : Key} {j : Nat} (mem : k ∈ (held j).map Prod.fst) : k.1 = j := by
  simp [held] at mem
  rcases mem with rfl|rfl <;> rfl

theorem runtime (g : File) (d : Owners) (r : Plan) (m : Memory) (x : Item) :
    (destination g d r m x).constantFloor = none := rfl

theorem early {j : Nat} {r : Plan} (lt : j < m.blocks.size) :
    (destination g d r m x).blocks[j]? = m.blocks[j]? := by
  simp [destination,Array.getElem?_push,Nat.ne_of_lt lt]

theorem place (h : Frame c g d none q m) (x : Item) :
    heap γ m ⊢ |==> (heap γ (destination g d q.plan m x) ∗ tickets γ (held m.blocks.size)) := by
  have nz : m.blocks.size ≠ 0 := by have := h.order; omega
  have present : (destination g d q.plan m x).blocks[m.blocks.size]? = some (some (pending g.keep)) :=
    by simp [destination]
  refine Batch.issue (by simp [held,ownerKey,cellKey]) ?_ ?_ ?_
  · intro k e mem
    simp [held] at mem
    rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .allocation ⟨nz,present,rfl,rfl,rfl⟩
    · exact .element (a := ⟨m.blocks.size,0⟩) ⟨nz,present,Nat.zero_lt_one,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · intro k e ok mem
    obtain ⟨_,present⟩ := ok.present
    exact Nat.ne_of_lt (Array.getElem?_eq_some_iff.mp present).choose (held_keys mem)
  · intro k e ok
    obtain ⟨_,present⟩ := ok.present
    exact ok.transport (early (Array.getElem?_eq_some_iff.mp present).choose) rfl

theorem slot (nz : ptr.index ≠ 0) (here : u.blocks[ptr.index]? = some (some (ptr.block id)))
    (rt : u.constantFloor = none) :
    Slot u ptr.loc (ptr.block id) 0 ptrTy .live (.ptr ptr.pointer) :=
  ⟨nz,here,Nat.zero_lt_one,rfl,rfl,rfl,by simp [loc,block],trivial,rt⟩

theorem beginLife (nz : ptr.index ≠ 0) (old : m.blocks[ptr.index]? = some (some (pending id)))
    (here : u.blocks[ptr.index]? = some (some (ptr.block id)))
    (keep : ∀ j, j ≠ ptr.index → u.blocks[j]? = m.blocks[j]?) (rt : u.constantFloor = none) :
    heap γ m ∗ tickets γ (held ptr.index) ⊢ |==> (heap γ u ∗ ptr.rights γ) := by
  let batch : Batch :=
    [(ownerKey ptr.index,.owner .auto ptrTy 1),(cellKey ptr.loc,.cell 0 ptrTy .live (.ptr ptr.pointer))]
  have all : Covers m (held ptr.index) (fun j => j = ptr.index) := by
    intro k e h eq
    rcases h.single eq old rfl with rfl|rfl <;> simp [held]
  have valid : ∀ k e, (k,e) ∈ batch → Indexed.Valid u k e := by
    intro k e mem
    simp [batch] at mem
    rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .allocation ⟨nz,here,rfl,rfl,rfl⟩
    · exact .element (slot nz here rt)
  have update := heap.exchange (γ := γ) all (ys := batch) (by simp [batch,ownerKey,cellKey,loc])
    valid (fun _ mem => .inl (held_keys mem)) (fun j _ ne => keep j ne) rt
  dsimp only [batch,tickets] at update
  unfold rights owner cell
  iintro H
  imod update $$ H with ⟨W,O,S,-⟩
  imodintro
  iframe

end Saved
end Theseus.Library.Mini.Caller
