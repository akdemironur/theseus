import Theseus.Logic.Inventory

noncomputable section
namespace Theseus.Logic
open Iris Iris.BI
local bi (IProp CppGF)

def intEntry (g : Nat) (n : Int) := Entry.cell g .int .live (.num n)

/-- Scalar clients use a restricted interpretation of the common map.
Every issued key must designate the only element of a live integer. -/
def Models (m : Memory) : Facts := fun k e =>
  ∃ a b n, HasInt m a b n ∧ k = cellKey a ∧ e = intEntry b.generation n

def world (γ : GName) (m : Memory) : Assertion := inventory γ (Models m)

def point (γ : GName) (a : Addr) (g : Nat) (n : Int) : Assertion := iprop(
  ⌜a.index = 0⌝ ∗ ticket γ (cellKey a) (intEntry g n))

theorem exclusive (γ : GName) (a : Addr) (g g' : Nat) (n n' : Int) :
    point γ a g n ∗ point γ a g' n' ⊢ False := by
  unfold point
  iintro ⟨⟨-,H⟩,-,G⟩
  iapply ticket.exclusive $$ [$H $G]

theorem allocate (m : Memory) : ⊢ |==> ∃ γ, world γ m := inventory.allocate _

theorem cellKey.inj {a a' : Addr} (h : cellKey a = cellKey a') : a = a' := by
  cases a; cases a'
  simpa [cellKey] using h

theorem agreement (γ : GName) (m : Memory) (a : Addr) (g : Nat) (n : Int) :
    world γ m ∗ point γ a g n ⊢ ⌜∃ b, HasInt m a b n ∧ b.generation = g⌝ := by
  unfold world point
  iintro ⟨W,-,X⟩
  ihave %entry := inventory.lookup $$ [$W $X]
  ipureintro
  obtain ⟨a',b,y,h,eq,val⟩ := entry
  cases cellKey.inj eq
  simp only [intEntry, Entry.cell.injEq, Value.num.injEq] at val
  exact ⟨b, val.2.2.2.symm ▸ h,val.1.symm⟩

variable {γ : GName} {m m' : Memory} {a : Addr} {b : Block} {n : Int} {g : Nat}

def Preserves (m m' : Memory) (a : Addr) : Prop :=
  ∀ j b n, a.block ≠ j → HasInt m ⟨j,0⟩ b n → HasInt m' ⟨j,0⟩ b n

theorem HasInt.transport (h : HasInt m a b n)
    (same : m'.blocks[a.block]? = m.blocks[a.block]?) (runtime : m'.constantFloor = none) :
    HasInt m' a b n :=
  ⟨h.nz,h.idx,same.trans h.present,h.ty,h.size,h.live,h.scalar,h.cells,runtime⟩

theorem world.transport {out : Memory}
    (tr : ∀ j b n, HasInt m ⟨j,0⟩ b n → HasInt out ⟨j,0⟩ b n) :
    world γ m ⊢ world γ out := by
  apply inventory.map
  rintro _ _ ⟨⟨j,i⟩,c,z,h,rfl,rfl⟩
  have idx : i = 0 := h.idx
  subst i
  exact ⟨_,_,_,tr j c z h,rfl,rfl⟩

theorem Preserves.exceptKey (pres : Preserves m m' a) (idx : a.index = 0) :
    ExceptKey (cellKey a) (Models m) (Models m') := by
  rintro _ _ ne ⟨⟨j,i⟩,c,z,h,rfl,rfl⟩
  have zero : i = 0 := h.idx
  subst i
  have diff : a.block ≠ j := fun eq => ne (by simp [cellKey,eq,idx])
  exact ⟨_,_,_,pres j c z diff h,rfl,rfl⟩

theorem initialize_point (h : HasInt m' a b n) (free : ∀ c z, ¬HasInt m a c z)
    (pres : Preserves m m' a) :
    world γ m ⊢ |==> (world γ m' ∗ point γ a b.generation n) := by
  have no : ∀ e, ¬Models m (cellKey a) e := by
    rintro e ⟨d,c,z,hc,eq,_⟩
    cases cellKey.inj eq
    exact free c z hc
  unfold world point
  iintro W
  imod inventory.issue no (pres.exceptKey h.idx) (e := intEntry b.generation n)
    ⟨a,b,n,h,rfl,rfl⟩ $$ W with ⟨W,X⟩
  imodintro
  iframe
  ipureintro
  exact h.idx

theorem fresh_point (h : HasInt m' a b n) (new : m.blocks[a.block]? = none)
    (pres : Preserves m m' a) :
    world γ m ⊢ |==> (world γ m' ∗ point γ a b.generation n) := by
  apply initialize_point h _ pres
  intro c z hc
  have := hc.present
  simp [new] at this

theorem change_point {b' : Block} {z : Int} (next : HasInt m' a b' z)
    (pres : Preserves m m' a) :
    world γ m ∗ point γ a g n ⊢ |==> (world γ m' ∗ point γ a b'.generation z) := by
  unfold world point
  iintro ⟨W,%idx,X⟩
  imod inventory.update (pres.exceptKey idx) (e' := intEntry b'.generation z)
    ⟨a,b',z,next,rfl,rfl⟩ $$ [$W $X] with ⟨W,X⟩
  imodintro
  iframe
  ipureintro
  exact idx

theorem write_point (h : HasInt m a b n) (z : Int) :
    world γ m ∗ point γ a b.generation n ⊢
      |==> (world γ (putInt m a b z) ∗ point γ a b.generation z) := by
  apply change_point (h.put z)
  intro j c y ne hy
  exact hy.transport (by simp [putInt, ne]) h.runtime

theorem end_point (_dead : m'.blocks[a.block]? = some none) (pres : Preserves m m' a) :
    world γ m ∗ point γ a g n ⊢ |==> world γ m' := by
  unfold world point
  iintro ⟨W,%idx,X⟩
  iapply inventory.retire (pres.exceptKey idx) $$ [$W $X]

theorem stale (dead : m.blocks[a.block]? = some none) :
    world γ m ∗ point γ a g n ⊢ False := by
  refine (agreement γ m a g n).trans ?_
  iintro %bad
  obtain ⟨_,ok,_⟩ := bad
  have he := ok.present
  rw [dead] at he
  cases he

end Theseus.Logic
