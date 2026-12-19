import Theseus.Library.IntList.Exchange
import Theseus.Library.IntList.Automatic
import Theseus.Library.IntList.Drain
import Theseus.Library.OneField

/-! The physical effects of changing the receiver phase, draining the
    chain and retiring the two remaining automatic blocks. -/
namespace Theseus.Library.IntList
open Logic Logic.Indexed
variable {m : Memory} {s : Site} {xs : List Node}

namespace Destructor

def single (s : Site) : OneField.Site := ⟨cls,s.id,"d4",s.root,s.root+1⟩
def during (m : Memory) (s : Site) := OneField.ending m (single s)
def after (m : Memory) (s : Site) (xs : List Node) :=
  Method.padded (drain (during m s) s xs) (xs.length+1+1)

@[simp] theorem during_size : (during m s).blocks.size = m.blocks.size := by
  simp [during,OneField.ending,OneField.replace]

theorem ready (h : Ready m s xs) : Ready (during m s) s xs .destroying := by
  have lt : s.root < m.blocks.size := Nat.lt_trans (Nat.lt_succ_self _) h.layout.bound
  refine ⟨h.nz,?_,h.field.transport ?_ h.runtime,h.chain.transport ?_ h.runtime,h.sep,h.distinct⟩
  · simp [during,OneField.ending,OneField.replace,single,lt]
    rfl
  · simp [during,OneField.ending,OneField.replace,single,Site.field]
  · intro j hj
    have ne : s.root ≠ j := by
      rintro rfl
      exact h.distinct _ (by simp [Site.owns]) hj
    simp [during,OneField.ending,OneField.replace,single,ne]

theorem guarded (h : Ready m s xs) (g : Guarded m) : Guarded (during m s) := by
  simpa only [Guarded,during,OneField.ending,OneField.replace,single,
    Array.getElem?_setIfInBounds_ne h.nz] using g

def out (m : Memory) (s : Site) (xs : List Node) :=
  OneField.retired (after m s xs) (single s) ptrTy (.ptr .null)

theorem effects (h : Ready m s xs) (g : Guarded m) :
    Destroyed s xs m (out m s xs) ∧ Guarded (out m s xs) := by
  have lt := h.layout.bound
  have post : (after m s xs).blocks.size = m.blocks.size + 2 + xs.length := by
    simp only [after,padded_size,drain.size,during_size]; omega
  have scopes : (out m s xs).scopes = m.scopes := by
    change (drain (during m s) s xs).scopes = m.scopes
    rw [drain.scopes]; rfl
  have rt : (out m s xs).constantFloor = none := by
    simpa [Memory.constantFloor,scopes] using h.runtime
  have size : (out m s xs).blocks.size = (after m s xs).blocks.size := by
    simp [out,OneField.retired,OneField.replace]
  have old : ∀ j, ¬s.owns j → (out m s xs).blocks[j]? = (after m s xs).blocks[j]? := by
    intro j outside
    unfold Site.owns at outside
    have a : s.root ≠ j := by omega
    have b : s.root+1 ≠ j := by omega
    simp [out,OneField.retired,OneField.replace,single,a,b]
  have dead : ∀ j, footprint s xs j → (out m s xs).blocks[j]? = some none := by
    intro j mem
    rcases mem with own | node
    · unfold Site.owns at own
      have positions : j = s.root ∨ j = s.root+1 := by omega
      have hdr : s.root < (after m s xs).blocks.size := by omega
      have field : s.root+1 < (after m s xs).blocks.size := by omega
      rcases positions with rfl | rfl <;>
        simp [out,OneField.retired,OneField.replace,single,hdr,field]
    · rw [old _ (fun own => h.distinct _ own node)]
      have ended := (ready h).dead node
      exact (Object.holes_at (Array.getElem?_eq_some_iff.mp ended).choose _).trans ended
  have same : ∀ j, j < m.blocks.size → ¬footprint s xs j →
      (out m s xs).blocks[j]? = m.blocks[j]? := by
    intro j bound outside
    have skip : ¬ s.owns j := fun own => outside (.inl own)
    have nr : s.root ≠ j := by unfold Site.owns at skip; omega
    have nf : s.field.block ≠ j := fun e => skip (e ▸ s.ownsField)
    have here : j < (drain (during m s) s xs).blocks.size := by simpa using bound
    rw [old _ skip]
    refine (Object.holes_at here _).trans ((drain.same nf
      (fun own => outside (.inr own))).trans ?_)
    simp [during,OneField.ending,OneField.replace,single,nr]
  have zero : ¬ footprint s xs 0 := by
    rintro (own|⟨n,mem,within⟩)
    · exact h.nz (Nat.eq_zero_of_le_zero own.1)
    · exact (h.layout.nodes _ mem).nz (Nat.eq_zero_of_le_zero within.1)
  refine ⟨⟨scopes,rt,size.trans post,?_,dead,same⟩,(same 0 (Nat.pos_of_ne_zero g.nz) zero).trans g⟩
  intro j lo hi
  rw [old _ (by unfold Site.owns; omega)]
  exact (Changes.holes (drain (during m s) s xs) (xs.length+1+1) (fun _ => False)).retired j
    (by simpa using lo) (size ▸ hi)

end Destructor

/-- Count only live-to-absent transitions. A previous hole is never a
new disposal. Besides the receiver and head, each retired block belongs
to a node that could be reached by following links in the old store. -/
theorem Destroyed.reclaimed_iff {out : Memory} (post : Destroyed s xs m out)
    (h : Ready m s xs) (j : Nat) :
    ((∃ b, m.blocks[j]? = some (some b)) ∧ out.blocks[j]? = some none) ↔
      s.owns j ∨ ∃ a, reaches m (top xs) a ∧ a.block ≤ j ∧ j ≤ a.block+2 := by
  constructor
  · rintro ⟨⟨b,old⟩,gone⟩
    have mem : footprint s xs j := by
      apply Classical.byContradiction
      intro outside
      rw [post.other _ (Array.getElem?_eq_some_iff.mp old).choose outside,old] at gone
      cases gone
    rcases mem with own | ⟨n,mem,lo,hi⟩
    · exact .inl own
    · exact .inr ⟨n.loc,h.reachable.mpr ⟨n,mem,rfl⟩,lo,hi⟩
  · rintro (own | ⟨a,reach,lo,hi⟩)
    · refine ⟨?_,post.expired _ (.inl own)⟩
      unfold Site.owns at own
      have pos : j = s.root ∨ j = s.root+1 := by omega
      rcases pos with rfl | rfl
      · exact ⟨_,h.header⟩
      · exact ⟨_,h.field.present⟩
    · have pair := h.clear_exact (j := j) |>.mpr ⟨a,reach,lo,hi⟩
      obtain ⟨n,mem,rfl⟩ := h.reachable.mp reach
      exact ⟨pair.1,post.expired _ (.inr ⟨n,mem,lo,hi⟩)⟩

noncomputable section
open Iris Iris.BI
local bi (IProp CppGF)
variable {γ : GName} {f : Fresh} {out : Memory}

theorem issue (born : Created f out) (ready : Ready out f.site []) :
    heap γ f.before ∗ emp ⊢ |==> (heap γ out ∗ representation γ f.site []) := by
  have fresh : ∀ k ∈ (resources f.site []).map Prod.fst,
      False ∨ f.before.blocks.size ≤ k.1 := by
    intro k mem
    rcases resources.member mem with site|inside
    · exact .inr site.1
    · exact (inside_nil inside).elim
  have alloc := heap.exchange (γ := γ) (m := f.before) (out := out) (xs := [])
    (W := fun _ => False) (fun _ _ _ e => e.elim)
    (resources.unique.mpr ⟨ready.sep,ready.distinct⟩) (fun _ _ h => resources.valid ready h)
    fresh (fun j lt _ => born.other j lt) born.runtime
  dsimp only [tickets] at alloc
  iintro H
  imod alloc $$ H with ⟨W,T⟩
  imodintro
  iframe W
  iapply representation.tickets_iff.2 $$ T

end
end Theseus.Library.IntList
