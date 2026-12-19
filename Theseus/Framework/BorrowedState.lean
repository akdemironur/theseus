import Theseus.Framework.Borrowed

noncomputable section
namespace Theseus.Framework.Borrowed
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

inductive Asset (α : Type) where
  | data (slot : Nat) (cells : List Int)
  | object (inst : Instance) (x : α)

variable {α : Type} {F : Family α} {m out : Memory} {s : Scope} {n j cost : Nat}
  {r : Instance} {x y : α} {W : Nat → Prop} {γ : GName} {a b : Asset α}
  {ds rest : List (Asset α)} {xs ys : List Int}

def Asset.slot : Asset α → Nat
  | .data j _ => j
  | .object r _ => r.root

def Asset.contains (width : Nat) (j : Nat) : Asset α → Prop
  | .data i _ => j = i
  | .object r _ => r.owns width j

def Token (F : Family α) (γ : GName) : Asset α → Assertion
  | .data j xs => iprop(owner γ j .auto .int xs.length ∗ slice γ (atSlot j) 0 xs)
  | .object r x => iprop(F.own r γ x ∗ owner γ r.base .auto .int r.size)

def Wallet (F : Family α) (γ : GName) : List (Asset α) → Assertion
  | [] => iprop(emp)
  | a::ds => iprop(Token F γ a ∗ Wallet F γ ds)

structure Plain (m : Memory) (j n : Nat) : Prop where
  nz : j ≠ 0
  block : ∃ b, m.blocks[j]? = some (some b) ∧ Library.ScalarExit.Simple b ∧
    b.size = n ∧ b.arraySite = none

def Supports (F : Family α) (m : Memory) : Asset α → Prop
  | .data j xs => Plain m j xs.length
  | .object r _ => F.live r m ∧ Plain m r.base r.size

structure Context (F : Family α) (m : Memory) (s : Scope) (n : Nat) (ds : List (Asset α)) : Prop where
  scopes : m.scopes = [s,{}]
  runtime : m.constantFloor = none
  size : m.blocks.size = n
  positive : n ≠ 0
  valid : ∀ u ∈ ds, Supports F m u
  cover : ∀ i b, m.blocks[i]? = some (some b) → ∃ u ∈ ds, u.contains F.width i

theorem Plain.transport (h : Plain m j n) (same : out.blocks[j]? = m.blocks[j]?) :
    Plain out j n := by
  obtain ⟨b,hb,rest⟩ := h.block
  exact ⟨h.nz,b,same.trans hb,rest⟩

theorem Plain.after (h : Plain m j n) (ch : Changes m out cost W) :
    Plain out j n := by
  obtain ⟨b,hb,rest⟩ := h.block
  obtain ⟨_,pres⟩ := ch.shape _ _ hb
  exact ⟨h.nz,_,pres,rest⟩

theorem Plain.range (h : Plain m j n) (rt : m.constantFloor = none) :
    Range m (atSlot j) n := by
  obtain ⟨b,hb,simple,sz,_⟩ := h.block
  exact ⟨h.nz,⟨b,hb,simple.2.1,simple.1.2.2.1,by simp [atSlot,sz]⟩,rt⟩

theorem Plain.bound (h : Plain m j n) : j < m.blocks.size := by
  obtain ⟨_,hb,_⟩ := h.block
  exact (Array.getElem?_eq_some_iff.mp hb).choose

theorem Supports.transport (h : Supports F m a) (rt : out.constantFloor = none)
    (same : ∀ j, a.contains F.width j → out.blocks[j]? = m.blocks[j]?) :
    Supports F out a := by
  cases a with
  | data _ _ => exact Plain.transport h (same _ rfl)
  | object r x =>
    obtain ⟨live,hb⟩ := h
    exact ⟨F.preserve live same rt,hb.transport (same _ (Or.inr rfl))⟩

theorem Supports.bound (h : Supports F m a) (inSlot : a.contains F.width j) :
    j < m.blocks.size := by
  cases a with
  | data i xs => exact (show j = i from inSlot).symm ▸ Plain.bound h
  | object r x =>
    obtain ⟨live,hb⟩ := h
    rcases inSlot with inRoot | rfl
    · exact Nat.lt_of_le_of_lt inRoot.2 (F.bound live)
    exact hb.bound

theorem Supports.extend (h : Supports F m a) (rt : out.constantFloor = none)
    (prior : ∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]?) :
    Supports F out a :=
  h.transport rt (fun j hj => prior j (h.bound hj))

theorem Context.perm (h : Context F m s n ds) (swap : ds.Perm rest) :
    Context F m s n rest := by
  refine ⟨h.scopes,h.runtime,h.size,h.positive,fun a ha => h.valid _ (swap.mem_iff.mpr ha),?_⟩
  intro i b hb
  obtain ⟨u,hu,addr⟩ := h.cover i b hb
  exact ⟨u,swap.mem_iff.mp hu,addr⟩

theorem Wallet.perm (swap : ds.Perm rest) : Wallet F γ ds ⊢ Wallet F γ rest := by
  induction swap with
  | nil => exact .rfl
  | cons u _ ih => exact sep_mono_right ih
  | swap a b ds => simp only [Wallet]; iintro ⟨A,B,F⟩; iframe
  | trans _ _ a b => exact BIBase.Entails.trans a b

/-- Search the ownership list by the physical result of lexical lookup.
    Each success includes a proof of the remainder under permutation. -/
inductive Select : Nat → List (Asset α) → Asset α → List (Asset α) → Prop where
  | first {a : Asset α} {ds} : Select a.slot (a::ds) a ds
  | later {a b : Asset α} {j ds rest} : Select j ds a rest → Select j (b::ds) a (b::rest)

theorem Select.perm (sel : Select j ds a rest) : ds.Perm (a::rest) := by
  induction sel with
  | first => exact .refl _
  | later _ ih => exact (List.Perm.cons _ ih).trans (.swap _ _ _)

theorem Select.get (sel : Select j ds a rest) :
    Wallet F γ ds ⊢ Token F γ a ∗ Wallet F γ rest := Wallet.perm sel.perm

end Theseus.Framework.Borrowed
