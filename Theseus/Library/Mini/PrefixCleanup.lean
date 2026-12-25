import Theseus.Library.Mini.Frontier
import Theseus.Library.Mini.DestroyRules
import Theseus.Library.ScalarExit

/-! Destruction of a copied prefix. The caller supplies the concrete
index destruction step. The original vector, exception and every
surviving hole are then accounted for by the same storage argument. -/
namespace Theseus.Library.Mini.Prefix
open Logic Logic.Indexed Theseus.Library.Dynamic Dynamic.Rollback

variable {p : Program} {m : Memory} {s t : Site} {q u : State} {j : Nat} {b : Budget}
  {k rest : Code} {vs : Stack} {code : Int}

def raised (m : Memory) (code : Int) := install m (errorBlock code)

def cleared (m : Memory) (code : Int) (j : Nat) := released (raised m code) j

structure Dropped (m out : Memory) (s : Site) (q : State) (t : Site) (u : State)
    (j : Nat) (b : Budget) (code : Int) : Prop where
  effect : Reclaim (cleared m code j) out (2*u.size+2) (u.touches t) (u.owns t)
  indexDead : out.blocks[j]? = some none
  exact : Expired (cleared m code j) out (u.owns t)
  old : Ready out s q
  budget : PlanAt out q.plan (counted b u.items)
  exception : out.blocks[m.blocks.size]? = some (some (errorBlock code))
  once : (t.entry :: releases u.items).Nodup

variable {ids : Names}

theorem Frame.dropTemp (drop : ∀ {m : Memory} {k : Code},
    Slot m ⟨j,0⟩ (index ids.cursor u.size) 0 .int .live (.num u.size) →
      To p (.live (.destroy "" (.loc ⟨j,0⟩) :: k) vs m) (.live k vs (released m j)))
    (link : Header.Linked library p) (f : Frame ids m s q t u j b)
    (room : m.blocks.size + 1 + 2*u.size + 2 ≤ 2^31) :
    ∃ out, Segment p (.live (.destroy "" (.loc ⟨j,0⟩) :: .destroy dtorName (.loc t.loc) :: k)
        vs (raised m code)) (.live k vs out) (t.entry :: releases u.items) ∧
        Dropped m out s q t u j b code := by
  have prior (r) : Kept m (raised m code) r := by
    intro lt
    simp [raised,install,Array.getElem?_push,Nat.ne_of_lt lt]
  have indexAt := f.slot.transport (out := raised m code)
    (prior _ (Array.getElem?_eq_some_iff.mp f.slot.present).choose) f.original.runtime
  have start := drop (k := .destroy dtorName (.loc t.loc) :: k) indexAt
  have keep (r) (free : r ≠ j) : Kept m (cleared m code j) r :=
    fun lt => (released_other _ free).trans (prior r lt)
  have size : (cleared m code j).blocks.size = m.blocks.size+1 := by
    rw [cleared,released_size];simp [raised,install]
  have tmp : Ready (cleared m code j) t u :=
    f.tmp.transport (fun r hit => keep r (by rintro rfl;exact f.outside.2 hit)) f.tmp.runtime
  have plan : PlanAt (cleared m code j) u.plan b := by
    rw [f.shared]
    exact f.plan.transport (fun r hit => keep r (by rintro rfl;exact f.outside.1 (.inr hit))) f.tmp.runtime
  obtain ⟨out,run,change,final⟩ := destroy (k := k) (vs := vs) link tmp plan f.legal (by rwa [size])
  have after : PlanAt out q.plan (counted b u.items) := f.shared ▸ final
  refine ⟨out,start.trans run,change,change.dead _ (released_at indexAt.present),
    tmp.destroy_exact final change,f.original.replan after.layout ?_,after,
    ?_,t.entries_once tmp.layout.legal.separate⟩
  · intro r own lt
    exact (change.same r (by omega) (fun hit => f.original_free own (.inl hit))).trans
      (keep r (by rintro rfl;exact f.outside.1 (.inl own)) lt)
  · rw [change.same _ (by omega) f.tmp.outside]
    have lt : j < m.blocks.size := (Array.getElem?_eq_some_iff.mp f.slot.present).choose
    exact (released_other _ (Nat.ne_of_gt lt)).trans (installed _ _)

variable {g : Growth} {mid out : Memory} {v : State} {cursor : String} {d : Nat}

theorem Dropped.size (gone : Dropped mid out s q g.f.site v (idx g) b code) :
    out.blocks.size = mid.blocks.size+1+(2*v.size+2) := by
  simp only [gone.effect.size,cleared,released_size,raised,install,Array.size_push]

theorem Dropped.earlier (gone : Dropped mid out s q g.f.site v (idx g) b code) (a : Frontier cursor g mid v d)
    (lt : j < g.f.bs.size) (no : ¬g.r.owns j) : out.blocks[j]? = g.f.bs[j]? := by
  have low := a.lower
  have free : j ≠ idx g := by unfold idx; omega
  have size : (cleared mid code (idx g)).blocks.size = mid.blocks.size+1 := by
    simp [cleared,released_size,raised,install]
  rw [gone.effect.same j (by omega) (a.away lt no),cleared,released_other _ free]
  have neq : j ≠ mid.blocks.size := by omega
  simp only [raised,install,Array.getElem?_push,ite_eq_right neq]
  exact a.old j lt no

theorem Dropped.holes (gone : Dropped mid out s q g.f.site v (idx g) b code) (a : Frontier cursor g mid v d)
    (lo : g.f.bs.size ≤ j) (hi : j < out.blocks.size) (ne : mid.blocks.size ≠ j) :
    out.blocks[j]? = some none := by
  rcases Nat.lt_or_ge j mid.blocks.size with lt|ge
  · by_cases eq : j = idx g
    · rw [eq]; exact gone.indexDead
    by_cases member : v.owns g.f.site j
    · exact gone.effect.freed _ member
    apply gone.effect.dead
    rw [cleared,released_other _ eq]
    simp only [raised,install,Array.getElem?_push,ite_eq_right (Ne.symm ne)]
    exact a.holes _ lo lt eq member
  · apply gone.effect.holes _ _ hi
    simp only [cleared,released_size,raised,install,Array.size_push]
    omega

end Theseus.Library.Mini.Prefix
