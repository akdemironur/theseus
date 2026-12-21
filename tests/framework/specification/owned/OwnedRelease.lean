import Theseus.Library.Unique.Contract
import Theseus.Library.Dynamic.Events

/-! A public client of release. All sites, holdings (including null), frames,
    stacks and link programs are abstract. No caller or implementation imports. -/
noncomputable section
namespace TransferCheck.Custody
open Theseus Logic Logic.Indexed Library.Unique AllocationTrace Iris Iris.BI
local bi (IProp CppGF)

variable {V : View} {m out : Memory} {s d : Site} {h : Holding} {γ : GName}
  {j : Nat} {x y : Int} {e : Exit} {w : Word}

/-- The member may change its cell map. Even there the storage metadata
    is preserved. Both private slots have already been retired at return. -/
theorem tokens (live : V.live m s)
    (post : Library.Unique.Post m out 2 (· = s.member) none) (t : Token) :
    Present out t ↔ Present m t := by
  by_cases member : t.block = s.member
  · obtain ⟨b,old⟩ := V.present (j := t.block) live (.inr member)
    obtain ⟨cells,new⟩ := post.changed _ b member old
    simp [Present,old,new]
  by_cases before : t.block < m.blocks.size
  · unfold Present
    rw [post.other _ before member (by simp)]
  have absent : m.blocks[t.block]? = none := Array.getElem?_eq_none (by omega)
  by_cases inside : t.block < out.blocks.size
  · simp [Present,absent,post.retired _ (by omega : m.blocks.size ≤ t.block) inside]
  · have absent' : out.blocks[t.block]? = none := Array.getElem?_eq_none (by omega)
    simp [Present,absent,absent']

structure Preserved (m out : Memory) (q : Point) : Prop where
  storage : ∀ t, Present out t ↔ Present m t
  net : difference (inventory m) (inventory out) = []
  same : ∀ j, q = some j → out.blocks[j]? = m.blocks[j]? ∧ Present out ⟨j,false,1⟩

theorem keeps (valid : V.valid m s h)
    (post : Library.Unique.Post m out 2 (· = s.member) none) :
    Preserved m out (targetOf h) := by
  have same := tokens valid.1 post
  refine ⟨same,?_,?_⟩
  · simp [difference,List.filter_eq_nil_iff,mem_iff,same]
  · intro j hj
    have before : Target m (some j) := hj ▸ valid.2
    have unchanged := post.other j before.bound
      (fun eq => V.outside valid.1 before (.inr eq)) (by simp)
    refine ⟨unchanged,(same _).mpr ?_⟩
    obtain ⟨b,alloc,_⟩ := before
    exact ⟨b,alloc.present,alloc.storage,alloc.extent⟩

def report (V : View) (γ : GName) (m : Memory) (s : Site) (h : Holding) : Ensures :=
  fun e out w => iprop(⌜Preserved m out (targetOf h)⌝ ∗ released V γ m s h e out w)

theorem reveal (valid : V.valid m s h) :
    released V γ m s h e out w ⊢ report V γ m s h e out w := by
  unfold report released
  iintro ⟨%fact,H⟩
  have kept := keeps valid fact.2.2.2.2
  iframe
  ipureintro
  exact ⟨kept,fact⟩

def Checked (p : Program) (V : View) : Prop :=
  ∀ γ m s h k vs, Object.Ordinary k → V.valid m s h → m.blocks.size + 2 ≤ 2^31 →
    Invocation γ p releaseName [.ptr s.loc] m (V.own γ s h) k vs (report V γ m s h)

theorem checked {p : Program} (release : Release p V) : Checked p V := by
  intro γ m s h k vs ordinary valid room i order stack hd
  exact (release γ m s h k vs ordinary valid room i order stack hd).consequence
    .rfl (fun _ _ _ => reveal valid)

theorem original {p : Program} (full : Checked p V) : Release p V := by
  intro γ m s h k vs ordinary valid room i order stack hd
  refine (full γ m s h k vs ordinary valid room i order stack hd).consequence .rfl ?_
  intro e out w
  unfold report
  iintro ⟨-,R⟩
  iexact R

/-- A release yielding a pointer cannot have destroyed its storage. -/
theorem noDisposal (ok : Preserved m out (some j)) : out.blocks[j]? ≠ some none := by
  obtain ⟨b,present,_⟩ := (ok.same j rfl).2
  intro bad
  rw [bad] at present
  cases present

/-- The released asset cannot still be held by this or any other owner. -/
theorem noSecondOwner :
    report V γ m s (some (j,x)) e out w ∗ V.own γ d (some (j,y)) ⊢ False := by
  unfold report released Library.Unique.View.own
  iintro ⟨⟨-,-,-,A⟩,-,B⟩
  iapply asset.exclusive $$ [$A $B]

#print axioms tokens
#print axioms keeps
#print axioms reveal
#print axioms checked
#print axioms original
#print axioms noDisposal
#print axioms noSecondOwner
end TransferCheck.Custody
