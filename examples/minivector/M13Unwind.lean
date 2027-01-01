import M12Cleanup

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
    (link : p = App.program) (f : Frame ids m s q t u j b)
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

/-! The pending exception stays allocated throughout destruction of
the temporary. Every completed copy has one destructor entry, in
reverse order, and all its blocks and the table are retired. -/
namespace Theseus.Library.Mini.Copy
open Logic Logic.Indexed Theseus.Library.Dynamic Dynamic.Rollback

variable {p : Program} {m : Memory} {s t : Site} {q u : State} {j : Nat} {b : Budget}
  {k rest : Code} {vs : Stack} {code : Int}

export Prefix (raised cleared)
abbrev Dropped := Prefix.Dropped

theorem Frame.dropTemp (link : p = App.program) (f : Frame m s q t u j b)
    (room : m.blocks.size + 1 + 2*u.size + 2 ≤ 2^31) :
    ∃ out, Segment p (.live (.destroy "" (.loc ⟨j,0⟩) :: .destroy dtorName (.loc t.loc) :: k)
        vs (raised m code)) (.live k vs out) (t.entry :: releases u.items) ∧
        Dropped m out s q t u j b code :=
  Prefix.Frame.dropTemp dropIndex link f room

theorem Frame.unwindFrom (link : p = App.program) (f : Frame m s q t u j b)
    (room : m.blocks.size + 1 + 2*u.size + 2 ≤ 2^31)
    (next : nextUnwind (Catch.object m.blocks.size) k = .cleanup [.leave] rest)
    (scope : ScopeOf m t j) (code : Int) :
    let ex := Catch.object m.blocks.size
    ∃ out, Segment p (.live (.propagate ex :: k) vs (raised m code))
        (.live (.expire :: .propagate ex :: rest) vs out) (t.entry :: releases u.items) ∧
      Dropped m out s q t u j b code := by
  let ex := Catch.object m.blocks.size
  let tail := Instr.expire :: .propagate ex :: rest
  obtain ⟨out,run,done⟩ := f.dropTemp (vs := vs) (k := tail) (code := code) link room
  have leave : To p (.live (.propagate ex :: k) vs (raised m code))
      (.live (.leave :: .propagate ex :: rest) vs (raised m code)) := by
    refine Segment.one ?_ rfl
    change [(dispatch p (.propagate ex) k vs (raised m code)).2] = _
    simp [dispatch,ex,next]
  have prior (r) : Kept m (raised m code) r := by
    intro lt
    simp [raised,install,Array.getElem?_push,Nat.ne_of_lt lt]
  have order := actions (scope.keep (out := raised m code) rfl)
    (f.slot.transport (prior _ (Array.getElem?_eq_some_iff.mp f.slot.present).choose) f.tmp.runtime)
    (f.tmp.extend prior f.tmp.runtime)
    (by rintro rfl; exact f.outside.2 (.inl (.inl (by simp [Site.owns]))))
  have start : To p (.live (.leave :: .propagate ex :: rest) vs (raised m code))
      (.live (.destroy "" (.loc ⟨j,0⟩) :: .destroy dtorName (.loc t.loc) :: tail) vs (raised m code)) := by
    refine Segment.one ?_ rfl
    change [Theseus.State.live (cleanupCode (raised m code) ++ .propagate ex :: rest) vs (raised m code)] = _
    simp [cleanupCode,order,tail]
  exact ⟨out,(leave.trans start).trans run,done⟩

theorem Frame.unwind (link : p = App.program) (f : Frame m s q t u j b)
    (room : m.blocks.size + 1 + 2*u.size + 2 ≤ 2^31)
    (next : nextUnwind (Catch.object m.blocks.size) k = .cleanup [.leave] rest)
    (scope : ScopeOf m t j) (code : Int) :
    let ex := Catch.object m.blocks.size
    ∃ out, Segment p (.live (.propagate ex :: again :: k) vs (raised m code))
        (.live (.expire :: .propagate ex :: rest) vs out) (t.entry :: releases u.items) ∧
      Dropped m out s q t u j b code :=
  f.unwindFrom (k := again :: k) link room (by simp [nextUnwind,next]) scope code

end Theseus.Library.Mini.Copy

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

/-! Growth either publishes fresh storage and expires the original
dynamic footprint, or keeps the original and publishes one exception.
The plan is external and may have spent credits on a failed attempt. -/
namespace Theseus.Library.Mini.Grow

def events (m : Memory) (xs : List Item) :=
  Site.entry ⟨"d10",m.blocks.size+3⟩ :: releases xs

def completedEvents (m : Memory) (xs : List Item) :=
  releases xs ++ [Site.entry ⟨"d10",m.blocks.size+3⟩]

theorem completed_once (m : Memory) {xs : List Item} (ok : separated xs) :
    (completedEvents m xs).Nodup := by
  let t : Site := ⟨"d10",m.blocks.size+3⟩
  have once := List.nodup_cons.mp (t.entries_once ok)
  apply List.nodup_append.mpr
  refine ⟨once.2,by simp,?_⟩
  rintro a ha b hb rfl
  exact once.1 ((List.mem_singleton.mp hb) ▸ ha)

structure RolledBack (m out : Memory) (r : Plan) (cost j : Nat) (code : Int) : Prop where
  effect : Added m out cost r.owns (Eq j)
  fresh : m.blocks.size ≤ j
  error : out.blocks[j]? = some (some (Dynamic.Rollback.errorBlock code))

structure Completed (m out : Memory) (s : Site) (q v : State) (cost : Nat) : Prop where
  effect : Added m out cost (q.touches s) v.dynamic
  fresh : ∀ j, v.dynamic j → m.blocks.size ≤ j
  expired : Expired m out q.dynamic
  shared : v.plan = q.plan

theorem Completed.invalidates {m out : Memory} {s : Site} {q v : State} {cost i : Nat} {x : Item}
    (step : Completed m out s q v cost) (borrow : q.Borrow i x) (j : Nat) :
    ¬v.Borrow j x := by
  have old := (step.expired x.root).mpr (.inr ⟨x,borrow.mem,by simp [Item.owns]⟩)
  obtain ⟨_,pres⟩ := old.1
  intro hit
  exact Nat.not_le_of_lt (Array.getElem?_eq_some_iff.mp pres).choose
    (step.fresh _ (.inr ⟨x,hit.mem,by simp [Item.owns]⟩))

end Theseus.Library.Mini.Grow
