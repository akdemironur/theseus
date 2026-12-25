import Theseus.Library.Mini.GrowPrefix

/-! Account for each slot in the growth scope. Only the index, the
temporary, its table and its completed elements can remain live above
the entry store. This accounting also covers holes left after a throw. -/
namespace Theseus.Library.Mini.Grow
open Logic Logic.Indexed

abbrev idx (g : Growth) := g.f.bs.size+9

abbrev Frontier := Prefix.Frontier Copy.names.cursor

variable {m out : Memory} {s : Site} {q v : State} {g : Growth} {j a d : Nat}
  {b c : Budget} {n : Nat} {last : Addr}

theorem prepare_retired (h : PlanAt g.f.before g.r b)
    (lo : g.f.bs.size+5 ≤ j) (hi : j < g.table) : (prepared g b).blocks[j]? = some none :=
  Prefix.prepare_retired (cursor := Copy.names.cursor) h lo hi

theorem Frontier.of_progress (h : PlanAt g.f.before g.r b) (pos : 0 < g.cap)
    (step : Copy.Progress (prepared g b) m s q g.f.site g.state v (idx g) c a d)
    (shared : q.plan = g.r) : Frontier g m v d :=
  Prefix.Frontier.of_progress (tmp := Copy.names.tmp) h pos step shared

theorem Frontier.apart (a : Frontier g m v d) (h : Ready g.f.before s q) :
    ∀ j, q.owns s j → ¬v.owns g.f.site j :=
  Prefix.Frontier.apart a h

theorem Frontier.away (a : Frontier g m v d)
    (lt : j < g.f.bs.size) (no : ¬g.r.owns j) : ¬v.touches g.f.site j :=
  Prefix.Frontier.away a lt no

theorem Frontier.older (a : Frontier (temp m s q n last) out v d)
    (h : Ready m s q) (lo : m.blocks.size ≤ j) (hi : j < m.blocks.size+3) :
    out.blocks[j]? = (frame m s n last).blocks[j]? :=
  a.old _ (by rw [temp_size]; exact hi)
    (fun hit => Nat.not_lt_of_ge lo (h.present (.inr hit)))

theorem Frontier.original (a : Frontier (temp m s q n last) out v d)
    (lt : j < m.blocks.size) (no : ¬q.plan.owns j) : out.blocks[j]? = m.blocks[j]? :=
  (a.old _ (by rw [temp_size]; omega) no).trans (prior lt)

end Theseus.Library.Mini.Grow
