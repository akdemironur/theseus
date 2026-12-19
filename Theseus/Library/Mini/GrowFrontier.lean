import Theseus.Library.Mini.GrowPrefix

/-! Account for each slot in the growth scope. Only the index, the
temporary, its table and its completed elements can remain live above
the entry store. This accounting also covers holes left after a throw. -/
namespace Theseus.Library.Mini.Grow
open Logic Logic.Indexed

abbrev idx (g : Growth) := g.f.bs.size+9

structure Frontier (g : Growth) (m : Memory) (v : State) (d : Nat) : Prop where
  scopes : m.scopes = indexed g (idx g) :: g.f.rest
  size : m.blocks.size = g.f.bs.size+10+7*v.size+d
  shared : v.plan = g.r
  cap : v.cap = g.cap
  table : v.table = g.table
  old : ∀ j, j < g.f.bs.size → ¬g.r.owns j → m.blocks[j]? = g.f.bs[j]?
  fresh : ∀ j, v.owns g.f.site j → g.f.bs.size ≤ j
  outside : ¬v.touches g.f.site (idx g)
  holes : ∀ j, g.f.bs.size ≤ j → j < m.blocks.size → j ≠ idx g →
    ¬v.owns g.f.site j → m.blocks[j]? = some none

variable {m out : Memory} {s : Site} {q v : State} {g : Growth} {j a d : Nat}
  {b c : Budget} {n : Nat} {last : Addr}

theorem prepare_retired (h : PlanAt g.f.before g.r b)
    (lo : g.f.bs.size+5 ≤ j) (hi : j < g.table) : (prepared g b).blocks[j]? = some none := by
  have lt : j < (g.result b).blocks.size := by
    rw [Growth.result_size h]
    unfold Growth.table at hi
    omega
  exact (prepare_prior lt).trans ((Growth.created h).retired j lo hi)

theorem Frontier.of_progress (h : PlanAt g.f.before g.r b) (pos : 0 < g.cap)
    (step : Copy.Progress (prepared g b) m s q g.f.site g.state v (idx g) c a d)
    (shared : q.plan = g.r) : Frontier g m v d := by
  have sz := prepare_size h
  have old (j : Nat) (lt : j < g.f.bs.size) (no : ¬g.r.owns j) :
      ¬Copy.writes g.f.site g.state (idx g) j := by
    rintro ((temp|plan)|eq)
    · exact Nat.not_le_of_lt lt (bounds temp).1
    · exact no plan
    · unfold idx at eq; omega
  have count : v.size = a := by simpa [Growth.state,State.size] using step.size
  have cap : v.cap = g.cap := step.cap
  have table : v.table = g.table := step.table
  refine ⟨step.effect.scopes,by rw [step.effect.size,sz,count]; omega,step.frame.shared.trans shared,
    cap,table,?_,?_,step.frame.outside.2,?_⟩
  · exact fun j lt no => (step.effect.same j (by omega) (old j lt no)).trans
      (prepare_earlier h lt no)
  · rintro j (site|⟨_,eq⟩|item)
    · exact site.1
    · rw [← eq,table]; simp [Growth.table]
    rcases step.fresh j item with ⟨_,mem,_⟩|high
    · cases mem
    · omega
  · intro j lo hi ne no
    rcases Nat.lt_or_ge j (prepared g b).blocks.size with lt|ge
    · have site : ¬g.f.site.owns j := fun own => no (.inl own)
      have above : g.f.bs.size+5 ≤ j :=
        Nat.lt_of_not_ge (fun le => site ⟨lo,le⟩)
      have diff : g.table ≠ j :=
        fun eq => no (.inr (.inl ⟨by rw [cap]; omega,table.trans eq⟩))
      unfold Growth.table at diff
      unfold idx at ne
      exact step.effect.dead j (prepare_retired h above (by unfold Growth.table; omega))
    exact step.effect.holes j ge hi (fun hit => no (.inr (.inr hit)))

theorem Frontier.apart (a : Frontier g m v d) (h : Ready g.f.before s q) :
    ∀ j, q.owns s j → ¬v.owns g.f.site j :=
  fun _ hit own => Nat.not_le_of_lt (h.present (.inl hit)) (a.fresh _ own)

theorem Frontier.away (a : Frontier g m v d)
    (lt : j < g.f.bs.size) (no : ¬g.r.owns j) : ¬v.touches g.f.site j := by
  rintro (hit|pl)
  · exact Nat.not_le_of_lt lt (a.fresh _ hit)
  · exact no (a.shared ▸ pl)

theorem Frontier.older (a : Frontier (temp m s q n last) out v d)
    (h : Ready m s q) (lo : m.blocks.size ≤ j) (hi : j < m.blocks.size+3) :
    out.blocks[j]? = (frame m s n last).blocks[j]? :=
  a.old _ (by rw [temp_size]; exact hi)
    (fun hit => Nat.not_lt_of_ge lo (h.present (.inr hit)))

theorem Frontier.original (a : Frontier (temp m s q n last) out v d)
    (lt : j < m.blocks.size) (no : ¬q.plan.owns j) : out.blocks[j]? = m.blocks[j]? :=
  (a.old _ (by rw [temp_size]; omega) no).trans (prior lt)

end Theseus.Library.Mini.Grow
