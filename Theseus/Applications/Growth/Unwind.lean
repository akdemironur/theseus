import Theseus.Applications.Growth.Setup
import Theseus.Library.Mini.DestroyRules
import Theseus.Library.ScalarExit

/-! A propagated exception stays allocated while the index and all successfully
constructed objects are retired. No extra action is owed for the failed copy. -/
namespace Theseus.Applications.Rebuild.Scan
open Library Library.Mini Mini.Grow
open Logic Logic.Indexed Theseus.Library.Dynamic Dynamic.Rollback

variable {p : Program} {m : Memory} {s t : Site} {q u : Mini.State} {j : Nat} {b : Budget}
  {k rest : Code} {vs : Stack} {code : Int}

def raised (m : Memory) (code : Int) := install m (errorBlock code)

def cleared (m : Memory) (code : Int) (j : Nat) := released (raised m code) j

structure Dropped (m out : Memory) (s : Site) (q : Mini.State) (t : Site) (u : Mini.State)
    (j : Nat) (b : Budget) (code : Int) : Prop where
  effect : Reclaim (cleared m code j) out (2*u.size+2) (u.touches t) (u.owns t)
  indexDead : out.blocks[j]? = some none
  exact : Expired (cleared m code j) out (u.owns t)
  old : Ready out s q
  budget : PlanAt out q.plan (counted b u.items)
  exception : out.blocks[m.blocks.size]? = some (some (errorBlock code))
  once : (t.entry :: releases u.items).Nodup

theorem Frame.dropTemp (link : Header.Linked library p) (f : Frame m s q t u j b)
    (room : m.blocks.size + 1 + 2*u.size + 2 ≤ 2^31) :
    ∃ out, Segment p (.live (.destroy "" (.loc ⟨j,0⟩) :: .destroy dtorName (.loc t.loc) :: k)
        vs (raised m code)) (.live k vs out) (t.entry :: releases u.items) ∧
        Dropped m out s q t u j b code := by
  have prior (r) : Kept m (raised m code) r := by
    intro lt
    simp [raised,install,Array.getElem?_push,Nat.ne_of_lt lt]
  have indexAt := f.slot.transport (out := raised m code)
    (prior _ (Array.getElem?_eq_some_iff.mp f.slot.present).choose) f.original.runtime
  have start := ScalarExit.destroy (p := p) (vs := vs) (k := .destroy dtorName (.loc t.loc) :: k)
    ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩ indexAt.nz indexAt.present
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

theorem Frame.unwindFrom (link : Header.Linked library p) (f : Frame m s q t u j b)
    (room : m.blocks.size + 1 + 2*u.size + 2 ≤ 2^31)
    (next : nextUnwind (Catch.object m.blocks.size) k = .cleanup [.leave] rest)
    (scope : ScopeOf m t j) (code : Int) :
    let ex := Catch.object m.blocks.size
    ∃ out, Segment p (.live (.propagate ex :: k) vs (raised m code))
        (.live (.expire :: .propagate ex :: rest) vs out) (t.entry :: releases u.items) ∧
      Dropped m out s q t u j b code := by
  let ex := Catch.object m.blocks.size
  obtain ⟨out,run,done⟩ := f.dropTemp (vs:=vs)
    (k:=.expire :: .propagate ex :: rest) (code:=code) link room
  have prior (r) : Kept m (raised m code) r := by
    intro lt
    simp [raised,install,Array.getElem?_push,Nat.ne_of_lt lt]
  have present := f.slot.present
  have tmp : (raised m code).blocks[t.root]? = some (some (t.header .live)) :=
    (f.tmp.extend prior f.tmp.runtime).layout.vector.direct.present
  have cursor := (prior _ (Array.getElem?_eq_some_iff.mp present).choose).trans present
  have apart : j ≠ t.root := by
    rintro rfl
    exact f.outside.2 (.inl (.inl (by simp [Site.owns])))
  have order := Framework.Retirement.Pair.order (scope.keep (out:=raised m code) rfl)
    cursor rfl tmp rfl apart
  exact ⟨out,Framework.Retirement.raised order (by simp) next run,done⟩

end Theseus.Applications.Rebuild.Scan
