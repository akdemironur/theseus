import Theseus.Library.Unique.Construct
import Theseus.Library.Unique.Transfer

/-! Exchange the reserved root permission for a constructed record.
Only the member is fresh at this point. Moving also rewrites the old
source handle while leaving its pointee available for the new owner. -/
noncomputable section
namespace Theseus.Library.Unique
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {γ : GName} {f : Fresh} {m out : Memory} {q : Point} {d : Site} {n : Nat}

theorem Pending.covers (h : Pending f m) :
    Covers m (reserveKeys f) (· = f.bs.size) := by
  intro k e ok inside
  exact List.mem_singleton.mpr (ok.record inside h.root rfl)

theorem reservation.tickets : reservation γ f ⊢ Logic.tickets γ (reserveKeys f) := by
  simp only [reservation,owner,reserveKeys,Logic.tickets]
  iintro H
  iframe

theorem handle.create (h : Pending f m) (post : Created f m out n (fun _ => False))
    (ok : Ready out (f.site m) q) :
    heap γ m ∗ reservation γ f ⊢ |==> (heap γ out ∗ handle γ (f.site m) q) := by
  have change := heap.exchange (γ := γ) h.covers (record.unique (q := q) ok.layout)
    (fun _ _ mem => record.valid ok mem)
    (fun _ mem => (record.inside mem).imp_right (fun eq => Nat.le_of_eq eq.symm))
    (fun j lt ne => post.other j lt ne id) post.runtime
  unfold handle
  iintro ⟨W,R⟩
  ihave T := reservation.tickets $$ R
  iapply change $$ [$W $T]

theorem handle.create_move (h : Pending f m) (old : Layout m d) (before : d.member < f.bs.size)
    (post : Created f m out 4 (· = d.member)) (ok : Ready out (f.site m) q)
    (empty : Ready out d none) :
    heap γ m ∗ reservation γ f ∗ handle γ d q ⊢
      |==> (heap γ out ∗ handle γ (f.site m) q ∗ handle γ d none) := by
  let give := record (f.site m) q ++ record d none
  have unique : (give.map Prod.fst).Nodup := by
    rw [show give = _ from rfl,List.map_append,List.nodup_append]
    refine ⟨record.unique ok.layout,record.unique empty.layout,?_⟩
    rintro k a k' b rfl
    have ne : (f.site m).root ≠ d.root :=
      Ne.symm (Nat.ne_of_lt (Nat.lt_trans old.before before))
    exact ok.layout.separate empty.layout ne (record.inside a) (record.inside b)
  have valid : ∀ k e, (k,e) ∈ give → Valid out k e := by
    intro k e mem
    exact (List.mem_append.mp mem).elim (record.valid ok) (record.valid empty)
  have change : heap γ m ∗ tickets γ (reserveKeys f ++ record d q) ⊢
      |==> (heap γ out ∗ tickets γ give) := by
    refine heap.exchange (h.covers.append (record.covers old)) unique valid ?_ ?_ post.runtime
    · intro k mem
      simp only [give,List.map_append,List.mem_append] at mem
      rcases mem with a | b
      · exact (record.inside a).imp Or.inl (fun eq => Nat.le_of_eq eq.symm)
      · exact .inl (.inr (record.inside b))
    intro j lt no
    exact post.other j lt (fun eq => no (.inl eq)) (fun eq => no (.inr (.inr eq)))
  unfold handle
  iintro ⟨W,R,H⟩
  ihave T := reservation.tickets $$ R
  ihave all := (tickets.append (reserveKeys f) (record d q)).2 $$ [$T $H]
  imod change $$ [$W $all] with ⟨W,H⟩
  imodintro
  iframe W
  iapply (tickets.append (record (f.site m) q) (record d none)).1 $$ H

end Theseus.Library.Unique
