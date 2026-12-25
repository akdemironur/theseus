import Theseus.Library.Mini.GrowFrontier
import Theseus.Library.Mini.CopyDrop

/-! During unwinding, the exception remains live above the completed
prefix. Destruction accounts for all temporary allocations, including
the index, without touching any original element. -/
namespace Theseus.Library.Mini.Grow
open Logic Logic.Indexed Theseus.Library.Dynamic Dynamic.Rollback

variable {m mid out : Memory} {s : Site} {q v : State} {g : Growth}
  {p : Program} {k : Code} {vs : Stack} {n j d : Nat} {last : Addr} {b : Budget} {code : Int}

abbrev afterScope (g : Growth) (out : Memory) : Memory := ⟨out.blocks,g.f.rest⟩

def Dropped (g : Growth) (mid out : Memory) (s : Site) (q v : State) (b : Budget) (code : Int) :=
  Copy.Dropped mid out s q g.f.site v (idx g) b code

theorem Frontier.lower (a : Frontier g mid v d) : g.f.bs.size+10 ≤ mid.blocks.size :=
  Prefix.Frontier.lower a

theorem Frontier.scope (a : Frontier g mid v d) (empty : g.f.sc = {}) :
    Copy.ScopeOf mid g.f.site (idx g) :=
  Copy.ScopeOf.keep (prepare_scope (b := Budget.initial) empty) a.scopes

theorem Frontier.expire (a : Frontier g mid v d) (empty : g.f.sc = {})
    (scopes : out.scopes = mid.scopes) (dead : out.blocks[idx g]? = some none)
    (gone : out.blocks[g.f.site.root]? = some none) :
    To p (.live (.expire :: k) vs out) (.live k vs (afterScope g out)) := by
  refine Copy.expire (scopes.trans a.scopes) ?_ dead gone
  simp [Prefix.indexed,Fresh.scheduled,Memory.schedule,Fresh.named,Fresh.site,Site.loc,empty]

theorem Dropped.size (gone : Dropped g mid out s q v b code) :
    out.blocks.size = mid.blocks.size+1+(2*v.size+2) := by
  simp only [gone.effect.size,Copy.cleared,released_size,Copy.raised,install,Array.size_push]

theorem Dropped.earlier (gone : Dropped g mid out s q v b code) (a : Frontier g mid v d)
    (lt : j < g.f.bs.size) (no : ¬g.r.owns j) : out.blocks[j]? = g.f.bs[j]? :=
  Prefix.Dropped.earlier gone a lt no

theorem Dropped.holes (gone : Dropped g mid out s q v b code) (a : Frontier g mid v d)
    (lo : g.f.bs.size ≤ j) (hi : j < out.blocks.size) (ne : mid.blocks.size ≠ j) :
    out.blocks[j]? = some none :=
  Prefix.Dropped.holes gone a lo hi ne

theorem Dropped.returning (gone : Dropped (temp m s q n last) mid out s q v b code)
    (a : Frontier (temp m s q n last) mid v d) (h : Ready m s q) :
    Returning m s n last (afterScope (temp m s q n last) out) :=
  Grow.returning h.runtime rfl (fun _ lo hi => gone.earlier a (by rw [temp_size]; exact hi)
    (fun hit => Nat.not_lt_of_ge lo (h.present (.inr hit))))

theorem Dropped.exit (gone : Dropped (temp m s q n last) mid out s q v b code)
    (a : Frontier (temp m s q n last) mid v d) (h : Ready m s q) :
    let ex := Catch.object mid.blocks.size
    To p (.live (.expire :: .propagate ex :: .endCall growName .void :: k) vs out)
      (.live (.propagate ex :: k) vs (close m (afterScope (temp m s q n last) out))) := by
  have root := gone.effect.freed (temp m s q n last).f.site.root (.inl (by simp [Site.owns]))
  exact (a.expire rfl gone.effect.scopes gone.indexDead root).trans (gone.returning a h).unwind

end Theseus.Library.Mini.Grow
