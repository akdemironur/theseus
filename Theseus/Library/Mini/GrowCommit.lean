import Theseus.Library.Mini.GrowFilled
import Theseus.Library.Mini.CommitFinish

/-! Commit only after the conditional append has completed. The moved
temporary is destroyed as an empty object. The original dynamic blocks
have expired and the temporary's table now belongs to the receiver. -/
namespace Theseus.Library.Mini.Grow
open Logic Logic.Indexed

def publication : Transfer.Commit :=
  ⟨"d21","d19","73:24","73:25","74:5","74:10","74:12","74:38"⟩

def Committed (g : Growth) (mid out : Memory) (s : Site) (q : State) : Prop :=
  Reclaim (publication.named mid s (indexed g (idx g)) g.f.rest) out (2*q.size+4)
    (Transfer.Commit.footprint s g.f.site q (idx g)) (Transfer.Commit.retired g.f.site q (idx g))

variable {p : Program} {m mid out : Memory} {s : Site} {q v : State}
  {b : Budget} {n j : Nat} {last : Addr} {k : Code} {vs : Stack} {g : Growth}

theorem index_owned (empty : g.f.sc = {}) :
    (indexed g (idx g)).owned = [idx g,g.f.site.root] := by
  simp [indexed,Fresh.scheduled,Memory.schedule,Fresh.named,empty,Fresh.site,Site.loc]

theorem Pending.old (h : Ready m s q) (f : Pending (temp m s q n last) mid v b q.size) :
    Ready mid s q :=
  h.replan f.plan.layout (fun _ own lt => f.frontier.original lt (h.layout.external _ own))

theorem Pending.context (h : Ready m s q) (f : Pending (temp m s q n last) mid v b q.size) :
    Context mid s q := by
  have lt := (Array.getElem?_eq_some_iff.mp h.layout.vector.direct.present).choose
  refine ⟨m.blocks.size,?_,by omega,h.outside,
    (f.frontier.older h (by omega) (by omega)).trans self⟩
  simp only [Memory.lookup,f.frontier.scopes]
  rfl

theorem publish (link : Header.Linked library p) (h : Ready m s q)
    (f : Pending (temp m s q n last) mid v b q.size) (ordinary : Object.Ordinary k)
    (room : mid.blocks.size+2*q.size+4 ≤ 2^31) :
    let g := temp m s q n last
    ∃ out, Segment p (.live (commitCode k) vs mid)
        (.live (.expire :: .endCall growName .void :: k) vs out) (releases q.items ++ [g.f.site.entry]) ∧
      Committed g mid out s q ∧ Ready out s v ∧ PlanAt out q.plan (counted b q.items) := by
  intro g
  have look : mid.lookup publication.tmpId = .ok (.loc g.f.site.loc) := by
    simp only [Memory.lookup,f.frontier.scopes]
    rfl
  have exits : (indexed g (idx g)).exits = [(dtorName,.loc g.f.site.loc)] := rfl
  have outside : ¬q.touches s (idx g) := by
    intro hit
    have lt := h.present hit
    change (temp m s q n last).f.bs.size+9 < m.blocks.size at lt
    rw [temp_size] at lt
    omega
  exact publication.finish (k := .endCall growName .void :: k) (vs := vs) link (f.old h) f.tmp
    f.plan f.legal f.frontier.shared (f.frontier.apart (ready h).enter) (f.context h)
    f.frontier.scopes (by decide) look (fun _ _ => ordinary _ _) room (index_owned rfl) exits
    outside f.frontier.outside ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩ f.slot.nz f.slot.present

theorem Committed.expire (done : Committed g mid out s q) (empty : g.f.sc = {}) :
    To p (.live (.expire :: k) vs out) (.live k vs (afterScope g out)) :=
  Copy.expire (sc := LocalReference.named (indexed g (idx g)) publication.aliasId s.loc)
    done.scopes (index_owned empty) (done.freed (idx g) (.inr (.inl rfl)))
    (done.freed g.f.site.root (.inr (.inr (by simp [Site.owns]))))

theorem Committed.keep (done : Committed g mid out s q)
    (a : Frontier g mid v 0) (lt : j < g.f.bs.size) (free : ¬q.touches s j) :
    out.blocks[j]? = mid.blocks[j]? := by
  have low := a.lower
  refine done.same _ (by change j < mid.blocks.size; omega) ?_
  rintro (hit|eq|obj)
  · exact free hit
  · unfold idx at eq; omega
  · exact Nat.not_le_of_lt lt obj.1

theorem Committed.returning (done : Committed (temp m s q n last) mid out s q)
    (a : Frontier (temp m s q n last) mid v 0) (h : Ready m s q) :
    Returning m s n last (afterScope (temp m s q n last) out) :=
  Grow.returning h.runtime rfl (fun _ lo hi =>
    (done.keep a (by rw [temp_size]; exact hi) (fun hit => Nat.not_lt_of_ge lo (h.present hit))).trans
      (a.older h lo hi))

theorem Committed.holes_after (done : Committed g mid out s q) (a : Frontier g mid v 0)
    (lo : g.f.bs.size ≤ j) (hi : j < out.blocks.size) (free : ¬v.dynamic j) :
    out.blocks[j]? = some none := by
  rcases Nat.lt_or_ge j mid.blocks.size with lt|ge
  · by_cases owned : Transfer.Commit.locals g.f.site (idx g) j
    · exact done.freed j (.inr owned)
    exact done.dead j (a.holes j lo lt (fun eq => owned (.inl eq.symm))
      (fun hit => hit.elim (fun site => owned (.inr site)) free))
  · exact done.holes j ge hi

end Theseus.Library.Mini.Grow
