import M10Copy

/-! Start the temporary and its scalar index. The plan is shared with the
original vector, while every object owned by the temporary is fresh. -/
namespace Theseus.Library.Mini.Grow
open Logic Logic.Indexed

def temp (m : Memory) (s : Site) (q : State) (n : Nat) (last : Addr) : Growth :=
  let a := frame m s n last
  ⟨⟨a.blocks,"d10",{},a.scopes⟩,q.plan,n⟩

abbrev indexed := Prefix.indexed Copy.names.cursor
abbrev prepared := Prefix.prepared Copy.names.cursor

variable {m : Memory} {s : Site} {n j : Nat} {last : Addr} {b : Budget} {q : State} {p : Program}
  {k : Code} {vs : Stack} {g : Growth} {stack : Stack} {i : Info} {order : List Nat}

theorem temp_plan (h : PlanAt m q.plan b) :
    PlanAt (temp m s q n last).f.before q.plan b := (plan h).enter

alias bounds := Prefix.bounds

theorem args (h : Ready m s q) (n : Nat) (last : Addr) :
    let g := temp m s q n last
    Eval p (Source.deref "66:20" planTy (Source.load "66:21" Source.plan))
      g.f.destination (.loc q.plan.loc) g.f.destination ∧
    Eval p (Source.readVar "66:27" "d8") g.f.destination (.num n) g.f.destination := by
  let g := temp m s q n last
  have prior' (j : Nat) (lt : j < (frame m s n last).blocks.size) :
      g.f.destination.blocks[j]? = (frame m s n last).blocks[j]? := by
    simp only [Fresh.destination,g,temp,Array.getElem?_push,ite_eq_right (Nat.ne_of_lt lt)]
  have rt : g.f.destination.constantFloor = none := runtime (n := n) (last := last) (s := s) h.runtime
  have original : Ready g.f.destination s q :=
    (ready (n := n) (last := last) h).extend prior' rt
  have lt := (Array.getElem?_eq_some_iff.mp h.layout.vector.direct.present).choose
  have ctx : Context g.f.destination s q :=
    ⟨m.blocks.size,rfl,by omega,h.outside,(prior' _ (by simp)).trans self⟩
  have read := (capacity (s := s) (n := n) (last := last) h.runtime).transport
    (out := g.f.destination) (prior' _ (by simp)) rt
  exact ⟨Eval.dereference ((ctx.inside original.vector).loadPlan "66:21")
    original.layout.plan.direct.designate,eval_read (Eval.var rfl) read (by intro hx; cases hx)⟩

theorem prepare_size (h : PlanAt g.f.before g.r b) :
    (prepared g b).blocks.size = g.f.bs.size+10 :=
  Prefix.prepare_size (cursor := Copy.names.cursor) h

theorem prepare_prior (lt : j < (g.result b).blocks.size) :
    (prepared g b).blocks[j]? = (g.result b).blocks[j]? :=
  Prefix.prepare_prior (cursor := Copy.names.cursor) lt

theorem prepare_earlier (h : PlanAt g.f.before g.r b)
    (lt : j < g.f.bs.size) (no : ¬g.r.owns j) :
    (prepared g b).blocks[j]? = g.f.bs[j]? :=
  Prefix.prepare_earlier (cursor := Copy.names.cursor) h lt no

private theorem index_step (g : Growth) (blocks : Array (Option Block))
    (nz : blocks.size ≠ 0) (lt : blocks.size < 2^31) :
    Exec p Source.growIndex ⟨blocks,g.f.scheduled :: g.f.rest⟩
      ⟨blocks.push (some (Copy.index 0)),indexed g blocks.size :: g.f.rest⟩ :=
  Automatic.Site.declareInt (s := ⟨"d11",blocks,g.f.scheduled,g.f.rest⟩)
    (loc := "mini_vector.hpp:67:13") (z := 0) nz lt (by unfold Fits; decide)

theorem init_index (h : PlanAt g.f.before g.r b) (room : g.f.bs.size+10 ≤ 2^31) :
    Exec p Source.growIndex (g.result b) (prepared g b) := by
  have sz := Growth.result_size h
  have eq : g.result b = ⟨(g.result b).blocks,g.f.scheduled :: g.f.rest⟩ := by
    rw [← (Growth.created h).scopes]
  unfold prepared Prefix.prepared
  generalize g.result b = m at sz eq ⊢
  rw [eq,← sz]
  exact index_step g m.blocks (by omega) (by omega)

theorem prepare (link : p = App.program) (h : Ready m s q) (budget : PlanAt m q.plan b)
    (room : m.blocks.size+13 ≤ 2^31) (legal : b.Legal) (ok : b.allocations ≠ 0)
    (le : n ≤ limit) (ordinary : Object.Ordinary k) :
    To p (.live (.exec Source.growTemp :: .exec Source.growIndex :: k) vs (frame m s n last).enter)
      (.live k vs (prepared (temp m s q n last) b)) := by
  let g := temp m s q n last
  have cap : g.f.bs.size+10 ≤ 2^31 := by simp [g,temp]; omega
  have hp : PlanAt g.f.before g.r b := temp_plan budget
  have evals := args (p := p) h n last
  refine (Growth.success (i := Source.info "66:16" ty) (k := .exec Source.growIndex :: k)
    link hp (by omega) rfl evals.1 evals.2 (fun _ _ => ordinary _ _) legal ok le).trans ?_
  exact init_index hp cap _ _

/-! Establish the actual loop invariant after constructing an empty
temporary, charging the plan once and declaring the local index. -/
theorem prepare_runtime (h : PlanAt g.f.before g.r b) :
    (prepared g b).constantFloor = none :=
  Prefix.prepare_runtime (cursor := Copy.names.cursor) h

theorem prepare_slot (h : PlanAt g.f.before g.r b) :
    Slot (prepared g b) ⟨g.f.bs.size+9,0⟩ (Copy.index 0) 0 .int .live (.num 0) :=
  Prefix.prepare_slot (cursor := Copy.names.cursor) h

theorem prepare_plan (h : PlanAt g.f.before g.r b) :
    PlanAt (prepared g b) g.r (b.spend .allocation) :=
  Prefix.prepare_plan (cursor := Copy.names.cursor) h

theorem prepare_tmp (h : PlanAt g.f.before g.r b) (pos : 0 < g.cap) (le : g.cap ≤ limit) :
    Ready (prepared g b) g.f.site g.state :=
  Prefix.prepare_tmp (cursor := Copy.names.cursor) h pos le

theorem prepare_old (h : Ready g.f.before s q) (plan : PlanAt g.f.before g.r b)
    (eq : g.r = q.plan) : Ready (prepared g b) s q :=
  Prefix.prepare_old (cursor := Copy.names.cursor) h plan eq

theorem prepare_scope (empty : g.f.sc = {}) :
    Copy.ScopeOf (prepared g b) g.f.site (g.f.bs.size+9) := by
  refine ⟨indexed g (g.f.bs.size+9),g.f.rest,rfl,?_,?_⟩
  · simp [indexed,Prefix.indexed,Fresh.scheduled,Memory.schedule,Fresh.named,Fresh.site,Site.loc,empty]
  · simp [indexed,Prefix.indexed,Fresh.scheduled,Memory.schedule,Fresh.named,empty]

theorem prepare_receiver (h : Ready m s q) (budget : PlanAt m q.plan b) (n : Nat) (last : Addr) :
    let g := temp m s q n last
    ∃ a : Nat, (prepared g b).lookup "this" = .ok (.loc ⟨a,0⟩) ∧ a ≠ 0 ∧
      ¬q.touches s a ∧ ¬Copy.writes g.f.site g.state (g.f.bs.size+9) a ∧
      (prepared g b).blocks[a]? = some (some (Method.self cls s.loc)) := by
  intro g
  have hp : PlanAt g.f.before g.r b := temp_plan budget
  have sz : g.f.bs.size = m.blocks.size+3 := size
  have lt := (Array.getElem?_eq_some_iff.mp h.layout.vector.direct.present).choose
  refine ⟨m.blocks.size,rfl,by omega,h.outside,?_,?_⟩
  · rintro ((obj|pl)|eq)
    · exact Nat.not_le_of_lt (by omega) (bounds obj).1
    · exact h.outside (.inr pl)
    · omega
  · exact (prepare_earlier hp (by omega) (fun hit => h.outside (.inr hit))).trans self

theorem seed (h : Ready m s q) (budget : PlanAt m q.plan b) (legal : b.Legal)
    (pos : 0 < n) (le : n ≤ limit) (space : q.size ≤ n) (last : Addr) :
    let g := temp m s q n last
    Copy.Frame (prepared g b) s q g.f.site g.state (g.f.bs.size+9) (b.spend .allocation) := by
  intro g
  have hp : PlanAt g.f.before g.r b := temp_plan budget
  have old : Ready g.f.before s q := (ready h).enter
  have fresh (j : Nat) (obj : q.touches s j) : j < g.f.bs.size := old.present obj
  refine ⟨prepare_old old hp rfl,prepare_tmp hp pos le,prepare_plan hp,legal.spend _,rfl,
    space,Nat.zero_le _,rfl,?_,rfl,?_,prepare_slot hp,⟨?_,?_⟩,prepare_receiver h budget n last⟩
  · exact fun j hit obj => Nat.not_le_of_lt (fresh j (.inl hit)) (bounds obj).1
  · rfl
  · intro hit
    have lt := fresh _ hit
    omega
  · rintro (obj|pl)
    · have hi := (bounds obj).2
      unfold Growth.table at hi
      omega
    · have lt := fresh _ (.inr pl)
      omega

/-! Enter the linked method, stop the failed temporary constructor or
run the copy loop. The exception site is above the three value parameters.
After propagation only the exception block is live there. -/
def tail (k : Code) : Code :=
  .exec Source.growLast :: .exec Source.growSelf :: .exec Source.growAssign ::
  .leave :: .endCall growName .void :: k

def loopCode (k : Code) := Instr.exec Source.copyLoop :: tail k

def refused (m : Memory) (s : Site) (q : State) (n : Nat) (last : Addr) :=
  close m (temp m s q n last).exception

theorem temp_size : (temp m s q n last).f.bs.size = m.blocks.size + 3 := size

theorem table_index : (temp m s q n last).table = m.blocks.size+11 := by
  rw [Growth.table,temp_size]

theorem no_table (link : p = App.program) (h : Ready m s q)
    (budget : PlanAt m q.plan b) (zero : b.allocations = 0)
    (hd : gather order stack = ([.ptr s.loc,.num n,.ptr last],vs))
    (ordinary : Object.Ordinary k) (safe : ∀ j, escapesCleanup (Catch.object j) k = false)
    (room : m.blocks.size+12 ≤ 2^31) :
    To p (.live (.invoke i growName order :: k) stack m)
      (.live (.propagate (Catch.object (m.blocks.size+11)) :: k) vs (refused m s q n last)) := by
  let g := temp m s q n last
  have hp : PlanAt g.f.before g.r b := temp_plan budget
  have sz : g.f.bs.size = m.blocks.size+3 := temp_size
  have evals := args (p := p) h n last
  have cap : g.f.bs.size+9 ≤ 2^31 := by omega
  have path := Growth.failure (vs := vs) (i := Source.info "66:16" ty)
    (k := .exec Source.growIndex :: loopCode k) link hp cap rfl evals.1 evals.2
    (fun _ _ => ordinary _ _) zero (safe _)
  have ret : Returning m s n last g.exception :=
    returning h.runtime rfl (fun _ _ lt =>
      Growth.failed_prior (g := g) (by rw [sz]; exact lt))
  refine (enter link h hd ordinary (by omega)).trans (path.trans ?_)
  refine (Growth.failed_scope (rest := .endCall growName .void :: k) rfl rfl).trans ?_
  rw [← table_index (s := s) (q := q) (n := n) (last := last)]
  exact ret.unwind

theorem refused_post (h : Ready m s q) (budget : PlanAt m q.plan b)
    (n : Nat) (last : Addr) :
    let out := refused m s q n last
    out.scopes = m.scopes ∧ out.blocks.size = m.blocks.size+12 ∧
    out.blocks[m.blocks.size+11]? = some (some (Dynamic.Rollback.errorBlock 71)) ∧
    (∀ j, m.blocks.size ≤ j → j < m.blocks.size+11 → out.blocks[j]? = some none) ∧
    (∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]?) ∧
    Ready out s q ∧ PlanAt out q.plan b := by
  have spec := Growth.failed_spec (temp m s q n last)
  rw [temp_size] at spec
  obtain ⟨sz,err,holes,keep⟩ := spec
  have ret : Returning m s n last (temp m s q n last).exception :=
    returning h.runtime rfl (fun j _ lt => keep j lt)
  exact ParameterFrame.refusal h budget ret sz err holes
    (fun j lt => (keep j (by omega)).trans (prior lt))

theorem copy_prefix (link : p = App.program) (h : Ready m s q)
    (budget : PlanAt m q.plan b) (legal : b.Legal) (ok : b.allocations ≠ 0)
    (pos : 0 < n) (le : n ≤ limit) (space : q.size ≤ n)
    (hd : gather order stack = ([.ptr s.loc,.num n,.ptr last],vs))
    (ordinary : Object.Ordinary k) (safe : ∀ j, escapesCleanup (Catch.object j) k = false)
    (room : m.blocks.size+7*q.size+14 ≤ 2^31) :
    let g := temp m s q n last
    Copy.Run p (.live (.invoke i growName order :: k) stack m) (prepared g b) s q g.f.site g.state
      (g.f.bs.size+9) (b.spend .allocation) (tail k) vs := by
  intro g
  have hp : PlanAt g.f.before g.r b := temp_plan budget
  have sz : g.f.bs.size = m.blocks.size+3 := temp_size
  have free : (prepared g b).blocks.size + 7*(q.size-g.state.size)+1 ≤ 2^31 := by
    rw [prepare_size hp]; omega
  have loop := Copy.loop (vs := vs) (k := tail k) link (seed h budget legal pos le space last)
    (fun _ _ => ordinary _ _) safe free
  exact loop.lead ((enter link h hd ordinary (by omega)).trans
    (prepare (k := loopCode k) link h budget (by omega) legal ok le (fun _ _ => ordinary _ _)))

end Theseus.Library.Mini.Grow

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
