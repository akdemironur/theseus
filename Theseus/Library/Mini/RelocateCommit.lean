import Theseus.Library.Mini.RelocateIndex

/-! Commit uses vector move assignment. The old dynamic blocks are
released in reverse order and the empty donor is destroyed. Both local
references and the index disappear before the method returns. -/
namespace Theseus.Library.Mini.Relocate
open Logic Logic.Indexed

def Published (m mid out last : Memory) (s : Site) (q : State) (n : Nat) :=
  Reclaim (commit.named out s (indexed m q n mid.blocks.size) m.scopes) last (2*q.size+4)
    (Transfer.Commit.footprint s (site m) q mid.blocks.size)
    (Transfer.Commit.retired (site m) q mid.blocks.size)

variable {p : Program} {m mid out last : Memory} {s : Site} {q u v w : State} {b : Budget}
  {n j : Nat} {k : Code} {vs : Stack}

namespace Moved

theorem size (z : Moved m mid out s q u v w n b) :
    out.blocks.size = m.blocks.size+(10+7*q.size) := by
  rw [z.change.size,begin_size,z.front.size,z.length]
  omega

theorem earlier (z : Moved m mid out s q u v w n b) (lt : j < m.blocks.size)
    (no : ¬q.touches s j) : out.blocks[j]? = m.blocks[j]? := by
  have before : j < mid.blocks.size := by rw [z.front.size];omega
  have keep : ¬writes q u mid.blocks.size j := by
    rintro (hit|hit|eq)
    · exact no (.inl (.inr (.inr hit)))
    · exact Nat.not_lt_of_ge (z.front.fresh j (.inr (.inr hit))) lt
    · exact Nat.ne_of_gt before eq
  exact (z.change.same _ (by rw [begin_size];omega) keep).trans
    ((begin_prior before).trans (z.front.earlier lt (fun pl => no (.inr pl))))

theorem holes (z : Moved m mid out s q u v w n b) (lo : m.blocks.size ≤ j)
    (hi : j < out.blocks.size) (unused : ¬w.dynamic j)
    (away : ¬Transfer.Commit.locals (site m) mid.blocks.size j) :
    out.blocks[j]? = some none := by
  rcases Nat.lt_or_ge j mid.blocks.size with lt|ge
  · have free : ¬u.owns (site m) j := by
      rw [z.tmp.dynamic] at unused
      exact not_or_intro (fun hit => away (.inr hit)) unused
    exact z.change.dead j ((begin_prior lt).trans (z.front.effect.holes j lo lt free))
  have ne : mid.blocks.size ≠ j := fun eq => away (.inl eq)
  exact z.change.retired _ (by rw [begin_size];omega) hi

theorem publish (link : Header.Linked library p) (z : Moved m mid out s q u v w n b)
    (ordinary : Object.Ordinary k) (room : out.blocks.size+2*q.size+4 ≤ 2^31) :
    ∃ last, Segment p (.live (publishCode k) vs out)
        (.live (.expire :: exit k) vs last) (releases q.items ++ [(site m).entry]) ∧
      Published m mid out last s q n ∧ Ready last s w ∧
      PlanAt last q.plan (counted (pay b (q.size+1)) q.items) := by
  have f := z.frame
  have scope : out.scopes = indexed m q n mid.blocks.size :: m.scopes := z.change.scopes
  obtain ⟨last,run,post,ready,plan⟩ := commit.finish (k := exit k) (vs := vs) link
    f.original f.tmp f.plan f.legal f.shared f.apart f.context scope (by decide) f.lookup
    (fun _ _ => ordinary _ _) (by rwa [z.old.size]) (owned m q n _) rfl
    f.outside.1 f.outside.2 ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩ f.slot.nz f.slot.present
  rw [z.old.events] at run
  rw [z.old.plan,z.old.counts,z.length] at plan
  unfold Transfer.Commit.footprint Transfer.Commit.retired at post
  rw [z.old.size,z.old.touches,z.old.dynamic] at post
  exact ⟨last,run,post,ready,plan⟩

end Moved

theorem Published.expire (done : Published m mid out last s q n) :
    To p (.live (.expire :: k) vs last) (.live k vs (strip m last)) :=
  Copy.expire (sc := LocalReference.named (indexed m q n mid.blocks.size) commit.aliasId s.loc)
    done.scopes (owned m q n _) (done.freed _ (.inr (.inl rfl)))
    (done.freed (site m).root (.inr (.inr (by simp [Site.owns]))))

theorem Published.completed (done : Published m mid out last s q n)
    (z : Moved m mid out s q u v w n b) (ready : Ready last s w) :
    Grow.Completed m (strip m last) s q w (14+9*q.size) := by
  have shared := z.tmp.plan.trans z.front.shared
  have current : Ready (strip m last) s w := ready.leaveBlock z.front.base.ready.runtime
  have before := z.front.size
  have after := z.size
  have same (j : Nat) (lt : j < m.blocks.size) (no : ¬q.touches s j) :
      (strip m last).blocks[j]? = m.blocks[j]? := by
    refine (done.same _ (show j < out.blocks.size by omega) ?_).trans (z.earlier lt no)
    rintro (hit|eq|obj)
    · exact no hit
    · omega
    · exact Nat.not_lt_of_ge obj.1 lt
  have cost : last.blocks.size = out.blocks.size+(2*q.size+4) := done.size
  refine ⟨⟨rfl,show last.blocks.size = _ by omega,?_,same,?_⟩,?_,
    Grow.Completed.exact z.front.base.ready current shared same (fun j dyn => done.freed j (.inl dyn)),
    shared⟩
  · intro j dead
    exact (same _ (Array.getElem?_eq_some_iff.mp dead).choose
      (fun hit => (z.front.base.ready.occupied hit).live dead)).trans dead
  · intro j lo hi unused
    rcases Nat.lt_or_ge j out.blocks.size with lt|ge
    · by_cases localSlot : Transfer.Commit.locals (site m) mid.blocks.size j
      · exact done.freed _ (.inr localSlot)
      exact done.dead _ (z.holes lo lt unused localSlot)
    exact done.holes _ ge hi
  · intro j dyn
    rw [z.tmp.dynamic] at dyn
    exact z.front.fresh _ (.inr dyn)

end Theseus.Library.Mini.Relocate
