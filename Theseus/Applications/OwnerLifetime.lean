import Theseus.Framework.Publication
import Theseus.Applications.OwnerInvariants

namespace Theseus.Applications.Owner
open Logic Logic.Indexed Library Library.Unique Framework

variable {m : Memory} {s : Site} {q : Point} {f : Fresh}

def place (f : Fresh) : Destination :=
  ⟨cls,f.id,field,dtorName,.int,f.bs.size,f.sc,f.rest⟩

theorem reserve (h : Pending f m) : (place f).Reserved m :=
  ⟨h.nz,h.scopes,h.root,h.runtime⟩

theorem separateReservation {j : Nat} (h : Pending f m) (own : Target m (some j)) :
    j ≠ f.bs.size := by
  rintro rfl
  obtain ⟨_,a,_⟩ := own
  cases Option.some.inj (Option.some.inj (h.root.symm.trans a.present))
  cases a.storage

theorem staged (h : Pending f m) (src : Ready m s q) (prior : s.member < f.bs.size) :
    Ready ((place f).start m) s q := by
  refine src.transport h.runtime ?_
  intro j lt owned
  apply (reserve h).unchanged lt
  rcases owned with (rfl|rfl)|rfl
  · exact Nat.ne_of_lt (Nat.lt_trans src.layout.before prior)
  · exact Nat.ne_of_lt prior
  · exact separateReservation h src.target

theorem cleared (d : Pending f m) (src : Ready m s q) (prior : s.member < f.bs.size) :
    Pending f (update m s q none) := by
  have post := (reserve d).keep src.cell (Nat.ne_of_lt prior) (ptr none)
  exact ⟨post.nz,post.scopes,post.present,post.runtime⟩

theorem createdAt (d : Pending f m) (q : Point) (n : Nat) :
    Created f m ((place f).published m (ptr q) n) (1+n) (fun _ => False) := by
  have publish := reserve d
  refine ⟨rfl,publish.publishedRuntime _ _,(place f).publishedSize _ _ _,
    fun j lt ne _ => (place f).other lt ne,?_,by simp⟩
  intro j lo hi
  let provisional := (place f).published m (ptr q) 0
  apply (Changes.holes provisional n (fun _ => False)).retired _ _ hi
  rw [show provisional.blocks.size = _ from (place f).publishedSize _ _ _]
  omega

theorem readyAt (d : Pending f m) (target : Target m q) (n : Nat) :
    Ready ((place f).published m (ptr q) n) (f.site m) q := by
  have r := reserve d
  have present := (place f).publishedField m (ptr q) n
  refine ⟨⟨d.nz,d.bound,r.publishedHeader _ _,⟨_,present⟩⟩,
    ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt d.bound),present,Nat.zero_lt_one,rfl,rfl,rfl,rfl,
      ptr_shape _,r.publishedRuntime _ _⟩,target.transport ?_⟩
  intro j eq lt
  subst q
  exact (place f).other lt (separateReservation d target)

theorem withWrite (pending : Pending f m) (src : Ready m s q) (prior : s.member < f.bs.size) :
    let out := (place f).published (update m s q none) (ptr q) 3
    Created f m out 4 (· = s.member) ∧ Ready out (f.site m) q ∧ Ready out s none := by
  intro out
  have change : Changes m (update m s q none) 0 (· = s.member) :=
    Changes.write src.cell (ptr none) rfl
  have size : (update m s q none).blocks.size = m.blocks.size := change.size
  have active := cleared pending src prior
  have valid := readyAt active (keepTarget src.target src.layout q none) 3
  have built := createdAt active q 3
  have same : f.site (update m s q none) = f.site m :=
    congrArg (fun j => Unique.Site.mk f.id f.bs.size j) size
  rw [same] at valid
  refine ⟨⟨built.scopes,built.runtime,built.size.trans (congrArg (· + 4) size),
    fun j lt ne absent => (built.other j (size.symm ▸ lt) ne id).trans (change.same j lt absent),
    fun j lo hi => built.retired j (size.symm ▸ lo) hi,?_⟩,valid,?_⟩
  · rintro j b rfl present
    obtain ⟨v,hv⟩ := change.shape _ _ present
    exact ⟨v,(built.other _ (size.symm ▸ src.layout.bound) (Nat.ne_of_lt prior) id).trans hv⟩
  · refine (src.write (r := none) trivial).transport built.runtime ?_
    intro j lt touch
    apply built.other j lt _ id
    rcases touch with (rfl|rfl)|eq
    · exact Nat.ne_of_lt (Nat.lt_trans src.layout.before prior)
    · exact Nat.ne_of_lt prior
    · cases eq

end Theseus.Applications.Owner
