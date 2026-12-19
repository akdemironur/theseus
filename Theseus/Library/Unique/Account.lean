import Theseus.Library.Unique.Flow

/-! Derive the disposal list from each method's postcondition. The
written footprint describes private class storage, so a change there
cannot be counted as a transfer or a free of a dynamic integer. -/
namespace Theseus.Library.Unique

def Private (m : Memory) (W : Nat → Prop) : Prop :=
  ∀ j, W j → (∃ b, m.blocks[j]? = some (some b)) ∧ ¬ Target m (some j)

def Missing (m : Memory) (W : Nat → Prop) := ∀ j, W j → ¬ Target m (some j)

variable {m mid out : Memory} {s d : Site} {q : Point} {j cost : Nat}
  {W X : Nat → Prop} {V : View} {f : Fresh} {x : Int}

theorem Private.missing (a : Private m W) : Missing m W := fun j w => (a j w).2

theorem Private.union (a : Private m W) (b : Private m X) :
    Private m (fun j => W j ∨ X j) := fun j w => w.elim (a j) (b j)

theorem Private.narrow (a : Private m W) (h : ∀ j, X j → W j) :
    Private m X := fun j w => a j (h j w)

theorem Private.empty (m : Memory) : Private m (fun _ => False) := fun _ w => w.elim

theorem View.private_blocks (V : View) (h : V.live m s) : Private m s.ownsBlock :=
  fun _ w => ⟨V.present h w,fun t => V.outside h t w⟩

theorem View.member (V : View) (h : V.live m s) : Private m (· = s.member) :=
  (V.private_blocks h).narrow (fun _ w => .inr w)

theorem Pending.private_block (h : Pending f m) : Private m (· = f.bs.size) := by
  rintro _ rfl
  refine ⟨⟨_,h.root⟩,?_⟩
  rintro ⟨b,a,_⟩
  cases Option.some.inj (Option.some.inj (h.root.symm.trans a.present))
  cases a.storage

theorem Flow.change (size : m.blocks.size ≤ out.blocks.size)
    (target : Target m q) (a : Private m W) (b : Missing out W)
    (other : ∀ j : Nat, j < m.blocks.size → ¬W j → q ≠ some j → out.blocks[j]? = m.blocks[j]?)
    (freed : ∀ j : Nat, q = some j → out.blocks[j]? = some none) :
    Flow m out q.toList := by
  have valid : ∀ j ∈ q.toList, Target m (some j) := by
    intro j mem
    have eq := Option.mem_toList.mp mem
    cases eq
    exact target
  have gone : ∀ j ∈ q.toList, out.blocks[j]? = some none :=
    fun j mem => freed j (Option.mem_toList.mp mem)
  refine ⟨size,by cases q <;> simp,gone,?_,?_⟩
  · intro j hole
    have lt := (Array.getElem?_eq_some_iff.mp hole).choose
    have ext : ¬W j := by
      intro w
      obtain ⟨_,hb⟩ := (a j w).1
      cases hb.symm.trans hole
    by_cases eq : q = some j
    · exact freed _ eq
    · exact (other j lt ext eq).trans hole
  intro j lt
  refine ⟨valid j,?_⟩
  by_cases mem : j ∈ q.toList
  · exact ⟨fun h => (h.absent (gone j mem)).elim,fun h => (h.2 mem).elim⟩
  by_cases w : W j
  · exact ⟨fun h => (b j w h).elim,fun h => ((a j w).2 h.1).elim⟩
  have eq := Target.iff_same (other j lt w (fun e => mem (Option.mem_toList.mpr e)))
  exact ⟨fun h => ⟨eq.mp h,mem⟩,fun h => eq.mpr h.1⟩

theorem Post.flow (h : Post m out cost W q) (target : Target m q)
    (a : Private m W) (b : Private out W) : Flow m out q.toList :=
  Flow.change (by rw [h.size]; omega) target a b.missing h.other h.freed

theorem Destroyed.flow (h : Destroyed s q m out) (target : Target m q)
    (a : Private m s.ownsBlock) : Flow m out q.toList :=
  Flow.change (by rw [h.size]; omega) target a
    (fun j own t => t.absent (h.expired j (.inl own)))
    (fun j lt other ne => h.other j lt (fun bad => bad.elim other ne))
    (fun j eq => h.expired j (.inr eq))

theorem Created.flow (h : Created f m out cost W) (pending : Pending f m)
    (live : V.live out (f.site m)) (a : Private m W) (b : Private out W) :
    Flow m out [] :=
  Flow.change (q := none) (by rw [h.size]; omega) trivial (pending.private_block.union a)
    (((V.private_blocks live).narrow (X := (· = f.bs.size)) (fun _ e => .inl e)).union b).missing
    (fun j lt ne _ => h.other j lt (fun e => ne (.inl e)) (fun w => ne (.inr w))) (by simp)

end Theseus.Library.Unique
