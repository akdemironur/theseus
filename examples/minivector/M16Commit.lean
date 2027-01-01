import M15Move

/-! Commit only after the conditional append has completed. The moved
temporary is destroyed as an empty object. The original dynamic blocks
have expired and the temporary's table now belongs to the receiver. -/
namespace Theseus.Library.Mini.Grow
open Logic Logic.Indexed

def publication : Transfer.Commit :=
  ⟨"d12","d10","73:24","73:25","74:5","74:10","74:12","74:38"⟩

def Committed (g : Growth) (mid out : Memory) (s : Site) (q : State) : Prop :=
  Reclaim (publication.named mid s (indexed g (idx g)) g.f.rest) out (2*q.size+4)
    (Transfer.Commit.footprint s g.f.site q (idx g)) (Transfer.Commit.retired g.f.site q (idx g))

variable {p : Program} {m mid out : Memory} {s : Site} {q v : State} {b : Budget} {n j : Nat}
  {last : Addr} {k : Code} {vs : Stack} {g : Growth}

theorem index_owned (empty : g.f.sc = {}) :
    (indexed g (idx g)).owned = [idx g,g.f.site.root] := by
  simp [indexed,Prefix.indexed,Fresh.scheduled,Memory.schedule,Fresh.named,empty,Fresh.site,Site.loc]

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

theorem publish (link : p = App.program) (h : Ready m s q)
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

/-! After the final scope exits, all three parameters, all private
call frames and the temporary are dead. Only the new dynamic table
and its live prefix may occupy slots above the original store. -/
theorem Completed.exact (old : Ready m s q) (current : Ready out s v)
    (shared : v.plan = q.plan)
    (same : ∀ j, j < m.blocks.size → ¬q.touches s j → out.blocks[j]? = m.blocks[j]?)
    (freed : ∀ j, q.dynamic j → out.blocks[j]? = some none) : Expired m out q.dynamic := by
  intro j
  constructor
  · rintro ⟨live,dead⟩
    have occupied : Occupied m j := live
    have hit : q.touches s j :=
      Classical.byContradiction (fun no => occupied.live ((same j occupied.lt no).symm.trans dead))
    rcases hit with (obj|dyn)|plan
    · exact ((current.vector.occupied obj).live dead).elim
    · exact dyn
    exact ((current.layout.plan.occupied (shared.symm ▸ plan)).live dead).elim
  exact fun dyn => ⟨old.occupied (.inl (.inr dyn)),freed j dyn⟩

theorem Committed.close (done : Committed (temp m s q n last) mid out s q)
    (a : Frontier (temp m s q n last) mid v 0) (h : Ready m s q)
    (next : Ready out s v) (budget : PlanAt out q.plan b) :
    let final := Grow.close m (afterScope (temp m s q n last) out)
    Completed m final s q v (17+7*v.size+2*q.size) ∧
    Ready final s v ∧ PlanAt final q.plan b := by
  intro final
  have ret := done.returning a h
  have shared : v.plan = q.plan := a.shared
  have fresh (j : Nat) (dyn : v.dynamic j) : m.blocks.size+3 ≤ j := by
    have low := a.fresh _ (.inr dyn)
    rwa [temp_size] at low
  have free (j : Nat) (lo : m.blocks.size ≤ j) (hi : j < m.blocks.size+3) : ¬v.touches s j := by
    rintro ((obj|dyn)|pl)
    · exact Nat.not_lt_of_ge lo (h.present (.inl (.inl obj)))
    · exact Nat.not_le_of_lt hi (fresh j dyn)
    · exact Nat.not_lt_of_ge lo (h.present (.inr (shared ▸ pl)))
  have current : Ready final s v :=
    close_Ready (next.leaveBlock (m := frame m s n last) (runtime h.runtime)) h.runtime free
  have charged : PlanAt final q.plan b :=
    close_plan (budget.leaveBlock (m := frame m s n last) (runtime h.runtime)) h.runtime
      (fun _ lo _ hit => Nat.not_lt_of_ge lo (h.present (.inr hit)))
  have same (j : Nat) (lt : j < m.blocks.size) (no : ¬q.touches s j) :
      final.blocks[j]? = m.blocks[j]? :=
    (close_other (j := j) (.inl lt)).trans
      ((done.keep a (by rw [temp_size]; omega) no).trans (a.original lt (fun pl => no (.inr pl))))
  have gone (j : Nat) (dyn : q.dynamic j) : final.blocks[j]? = some none :=
    ret.preserves (done.freed j (.inl dyn))
  have size : final.blocks.size = out.blocks.size := close_size
  refine ⟨⟨⟨rfl,?_,?_,same,?_⟩,fun j dyn => Nat.le_trans (by omega) (fresh j dyn),
    Completed.exact h current shared same gone,shared⟩,current,charged⟩
  · have cost : out.blocks.size = mid.blocks.size+(2*q.size+4) := done.size
    rw [size,cost,a.size,temp_size]
    omega
  · intro j dead
    exact (same j (Array.getElem?_eq_some_iff.mp dead).choose
      (fun hit => (h.occupied hit).live dead)).trans dead
  · intro j lo hi no
    rcases Nat.lt_or_ge j (m.blocks.size+3) with lt|ge
    · exact ret.dead lo lt
    rw [size] at hi
    exact ret.preserves (done.holes_after a (by rw [temp_size]; exact ge) hi no)

theorem commit (link : p = App.program) (h : Ready m s q)
    (f : Pending (temp m s q n last) mid v b q.size) (ordinary : Object.Ordinary k)
    (room : mid.blocks.size+2*q.size+4 ≤ 2^31) :
    ∃ out, Segment p (.live (commitCode k) vs mid) (.live k (.unit :: vs) out)
        (releases q.items ++ [(temp m s q n last).f.site.entry]) ∧
      Completed m out s q v (17+7*v.size+2*q.size) ∧ Ready out s v ∧
      PlanAt out q.plan (counted b q.items) := by
  obtain ⟨out,run,done,next,plan⟩ := publish (vs := vs) link h f ordinary room
  have ret := done.returning f.frontier h
  have tail := (done.expire (p := p) (vs := vs) rfl).trans (ret.normal (k := k))
  exact ⟨_,by simpa using run.trans tail,done.close f.frontier h next plan⟩

end Theseus.Library.Mini.Grow

/-! All paths through the linked copy_and_grow function from invocation
to the caller. The exception paths preserve the old representation. The
normal path invalidates old borrows and returns fresh, readable storage. -/
namespace Theseus.Library.Mini.Grow
open Logic Logic.Indexed

def TableFailure (p : Program) (start : Theseus.State) (m : Memory) (s : Site) (q : State)
    (b : Budget) (k : Code) (vs : Stack) :=
  ∃ out, To p start (.live (.propagate (Catch.object (m.blocks.size+11)) :: k) vs out) ∧
    RolledBack m out q.plan 12 (m.blocks.size+11) 71 ∧ Ready out s q ∧ PlanAt out q.plan b

def Success (p : Program) (start : Theseus.State) (m : Memory) (s : Site) (q : State)
    (n : Nat) (last : Option Item) (b : Budget) (k : Code) (vs : Stack) :=
  ∃ (v : State) (out : Memory) (paid : Budget), Copy.Passed (b.spend .allocation) v.size paid ∧
    v.size = count q last ∧ v.contents = desired q last ∧ v.cap = n ∧
    Segment p start (.live k (.unit :: vs) out) (completedEvents m q.items) ∧
    Completed m out s q v (17+7*v.size+2*q.size) ∧
    Ready out s v ∧ PlanAt out q.plan (counted paid q.items) ∧ (completedEvents m q.items).Nodup

def Result (p : Program) (start : Theseus.State) (m : Memory) (s : Site) (q : State)
    (n : Nat) (last : Option Item) (b : Budget) (k : Code) (vs : Stack) : Prop :=
  b.allocations = 0 ∧ TableFailure p start m s q b k vs ∨
  b.allocations ≠ 0 ∧ (Success p start m s q n last b k vs ∨
    Failure p start m s q b k vs (count q last))

variable {p : Program} {m : Memory} {s : Site} {q : State} {n : Nat}
  {last : Option Item} {b : Budget} {k : Code} {vs stack : Stack} {i : Info} {order : List Nat}
  {start : Theseus.State}

theorem Filled.commit (built : Filled p start m s q n last b k vs)
    (link : p = App.program) (h : Ready m s q) (ordinary : Object.Ordinary k)
    (room : m.blocks.size+9*q.size+24 ≤ 2^31) :
    Success p start m s q n last b k vs := by
  obtain ⟨mid,v,paid,f,steps,len,contents,path⟩ := built
  have size := f.frontier.size
  rw [temp_size] at size
  have bound := count_max q last
  obtain ⟨out,run,post,current,plan⟩ :=
    Grow.commit (vs := vs) link h f ordinary (by omega)
  have name : (temp m s q n (arg last)).f.site = ⟨"d10",m.blocks.size+3⟩ := by
    simp [temp,Fresh.site]
  rw [name] at run
  exact ⟨v,out,paid,steps,len,contents,f.frontier.cap,path.trans run,post,current,plan,
    completed_once _ h.layout.legal.separate⟩

theorem run (link : p = App.program) (h : Ready m s q)
    (budget : PlanAt m q.plan b) (legal : b.Legal) (guarded : m.blocks[0]? = some none)
    (input : Input Tracked.Members m s q last) (pos : 0 < n) (le : n ≤ limit)
    (space : count q last ≤ n) (hd : gather order stack = ([.ptr s.loc,.num n,.ptr (arg last)],vs))
    (ordinary : Object.Ordinary k) (safe : ∀ j, escapesCleanup (Catch.object j) k = false)
    (room : m.blocks.size+9*q.size+24 ≤ 2^31) :
    Result p (.live (.invoke i growName order :: k) stack m) m s q n last b k vs := by
  by_cases zero : b.allocations = 0
  · exact .inl ⟨zero,_,no_table link h budget zero hd ordinary safe (by omega),
      refused_rollback h budget n (arg last)⟩
  refine .inr ⟨zero,?_⟩
  rcases fill (i := i) link h budget legal zero guarded input pos le space hd ordinary safe
    (by omega) with built|failed
  · exact .inl (built.commit link h ordinary room)
  · exact .inr failed

end Theseus.Library.Mini.Grow
