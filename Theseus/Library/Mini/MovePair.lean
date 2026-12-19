import Theseus.Library.Mini.MoveAPI
import Theseus.Library.Mini.Exchange

/-! A disjoint pair of vector representations. Moving changes which
root owns the same table and item tickets. -/
noncomputable section
namespace Theseus.Library.Mini.Transfer
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def both (s : Site) (q : State) (t : Site) (r : State) :=
  resources s q ++ resources t r

variable {γ : GName} {m out : Memory} {s t : Site} {q r : State} {b : Budget}
  {k : Key} {e : Entry}

theorem both.member (mem : k ∈ (both s q t r).map Prod.fst) :
    q.owns s k.1 ∨ r.owns t k.1 := by
  rw [both,List.map_append,List.mem_append] at mem
  exact mem.imp resources.member resources.member

theorem both.unique (h : Ready m s q) (d : Ready m t r) (apart : ∀ j, q.owns s j → ¬r.owns t j) :
    ((both s q t r).map Prod.fst).Nodup := by
  rw [both,List.map_append,List.nodup_append]
  refine ⟨resources.unique h.layout,resources.unique d.layout,?_⟩
  rintro a ha b hb rfl
  exact apart _ (resources.member ha) (resources.member hb)

theorem both.valid (h : Ready m s q) (d : Ready m t r) (mem : (k,e) ∈ both s q t r) :
    Valid m k e :=
  (List.mem_append.mp mem).elim (resources.valid h) (resources.valid d)

theorem pair.tickets_iff :
    pair concrete γ s q t r ⊣⊢ tickets γ (both s q t r) :=
  (tickets.append _ _).symm

theorem owners.read (a : Layout m s q) (d : Layout m t r) (l : PlanLayout m q.plan) :
    heap γ m ∗ owners concrete concretePlan γ s q t r b ⊢
      ⌜Ready m s q ∧ Ready m t r ∧ PlanAt m q.plan b⌝ := by
  change heap γ m ∗ (representation γ s q ∗ representation γ t r) ∗ budget γ q.plan b ⊢ _
  iintro ⟨W,⟨V,T⟩,B⟩
  ihave %dst := representation.read a $$ [$W $V]
  ihave %src := representation.read d $$ [$W $T]
  ihave %plan := budget.read l $$ [$W $B]
  ipureintro
  exact ⟨dst,src,plan⟩

theorem apart_after (donor : Ready m t r) (diff : ∀ j, s.owns j → ¬t.owns j) :
    ∀ j, r.owns s j → ¬(State.empty r.plan).owns t j := by
  rintro j hit (member|⟨nz,_⟩|⟨_,hx,_⟩)
  · exact hit.elim (fun own => diff j own member) (donor.layout.distinct j member)
  · exact nz rfl
  · cases hx

theorem donor_after {j : Nat} (own : (State.empty r.plan).owns t j) : r.owns t j := by
  rcases own with member|⟨nz,_⟩|⟨_,hx,_⟩
  · exact .inl member
  · exact (nz rfl).elim
  · cases hx

end Theseus.Library.Mini.Transfer
