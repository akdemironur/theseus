import Theseus.Framework.ScalarFrame

/-! Issue private integer locations on entering an activation or reserving
    a scalar. Each private key carries its generation and live value until
    cleanup. A private key is removed only on an actual tombstone. -/
noncomputable section
namespace Theseus.Framework.Activation
open Logic Iris Iris.BI
local bi (IProp CppGF)

structure Held where
  address : Addr
  generation : Nat
  value : Int

def privateInts (γ : GName) : List Held → Assertion
  | [] => iprop(emp)
  | h :: hs => iprop(point γ h.address h.generation h.value ∗ privateInts γ hs)

def covered (γ : GName) (P : Assertion) (hs : List Held) :=
  iprop(P ∗ privateInts γ hs)

def vacancy (m : Memory) (a : Addr) :=
  {m with blocks := m.blocks.setIfInBounds a.block none}

def Vacant (m : Memory) (a : Addr) : Prop :=
  m.blocks[a.block]?.join = none ∨ activeInt m.blocks[a.block]? = false

variable {m out : Memory} {a : Addr} {b : Block} {n : Int} {g : Nat}
  {hs : List Held} {γ : GName}

/-- An inactive or absent integer can be initialized. -/
theorem grant (fresh : Vacant m a) (live : HasInt out a b n)
    (kept : Preserves m out a) :
    world γ m ⊢ |==> (world γ out ∗ point γ a b.generation n) := by
  apply initialize_point live _ kept
  intro slot z present
  rcases fresh with clear|inactive
  · rw [present.present] at clear
    contradiction
  · rw [present.present] at inactive
    simp [activeInt,present.ty,present.live] at inactive
    exact Bool.noConfusion (inactive rfl)

/-- The acquired list has the same order as the enclosing scope's ownership
    stack. Construct the permissions from the end back to the head. -/
def Supply (γ : GName) (m out : Memory) (ids : List Nat) (K : List Held → Prop) : Prop :=
  ∃ hs, ids = hs.map (·.address.block) ∧
    (world γ m ⊢ |==> (world γ out ∗ privateInts γ hs)) ∧ K hs

variable {ids : List Nat} {K : List Held → Prop}

theorem Supply.empty (kept : Preserves m out Addr.null) (tail : K []) :
    Supply γ m out [] K := by
  refine ⟨[], rfl, ?_, tail⟩
  iintro W
  ihave W := keepWorld kept $$ W
  imodintro
  simp only [privateInts]
  iframe

theorem Supply.cons {j : Nat} (live : HasInt out ⟨j,0⟩ b n)
    (fresh : Vacant (vacancy out ⟨j,0⟩) ⟨j,0⟩)
    (kept : Preserves (vacancy out ⟨j,0⟩) out ⟨j,0⟩)
    (tail : Supply γ m (vacancy out ⟨j,0⟩) ids
       (fun hs => K (⟨⟨j,0⟩,b.generation,n⟩ :: hs))) :
    Supply γ m out (j :: ids) K := by
  obtain ⟨hs,rfl,step,next⟩ := tail
  refine ⟨⟨⟨j,0⟩,b.generation,n⟩ :: hs, rfl, ?_, next⟩
  iintro W
  imod step $$ W with ⟨W,T⟩
  imod grant fresh live kept $$ W with ⟨W,H⟩
  imodintro
  simp only [privateInts]
  iframe

def Retire (γ : GName) (m out : Memory) (hs : List Held) : Prop :=
  (∀ h ∈ hs, out.blocks[h.address.block]? = some none) ∧
  (world γ m ∗ privateInts γ hs ⊢ |==> world γ out)

theorem Retire.empty (kept : Preserves m out Addr.null) : Retire γ m out [] := by
  refine ⟨by simp,?_⟩
  iintro ⟨W,-⟩
  imodintro
  iapply keepWorld kept $$ W

theorem Retire.cons (dead : out.blocks[a.block]? = some none)
    (retired : (vacancy m a).blocks[a.block]? = some none)
    (kept : Preserves m (vacancy m a) a) (tail : Retire γ (vacancy m a) out hs) :
    Retire γ m out (⟨a,g,n⟩ :: hs) := by
  refine ⟨?_,?_⟩
  · intro h mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact dead
    · exact tail.1 h mem
  simp only [privateInts]
  iintro ⟨W,H,T⟩
  imod end_point retired kept $$ [$W $H] with W
  iapply tail.2 $$ [$W $T]

end Theseus.Framework.Activation
