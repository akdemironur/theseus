import Theseus.Applications.Growth.Setup
import Theseus.Applications.Growth.Loop

/-! Table failure ends the constructor without scheduling its destructor.
A successfully created temporary proceeds through the checked loop. -/
namespace Theseus.Applications.Rebuild
open Library Library.Mini Mini.Grow
open Logic Logic.Indexed

def tail (k : Code) : Code :=
  .exec Syntax.takeLast :: .exec Syntax.bindSelf :: .exec Syntax.move ::
  .leave :: .endCall growName .void :: k

def loopCode (k : Code) := Instr.exec Syntax.loop :: tail k

def refused (m : Memory) (s : Site) (q : Mini.State) (n : Nat) (last : Addr) :=
  close m (temp m s q n last).exception

variable {m : Memory} {s : Site} {n j : Nat} {last : Addr} {b : Budget} {q : Mini.State}
  {p : Program} {k : Code} {vs stack : Stack} {i : Info} {order : List Nat}

theorem temp_size : (temp m s q n last).f.bs.size = m.blocks.size + 3 := size

theorem table_index : (temp m s q n last).table = m.blocks.size+11 := by
  rw [Growth.table,temp_size]

theorem no_table (link : Header.Linked library p) (h : Ready m s q)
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
  have path := Growth.failure (vs := vs) (i := Syntax.tmp.2.info)
    (k := .exec Syntax.cursor :: loopCode k) link hp cap rfl evals.1 evals.2
    (fun _ _ => ordinary _ _) zero (safe _)
  have ret : Returning m s n last g.exception :=
    returning h.runtime rfl (fun _ _ lt =>
      Growth.failed_prior (g := g) (by rw [sz]; exact lt))
  refine (enter link h hd ordinary (by omega)).trans (path.trans ?_)
  refine (Growth.failed_scope (rest := .endCall growName .void :: k) rfl rfl).trans ?_
  rw [← table_index (s := s) (q := q) (n := n) (last := last)]
  exact ret.unwind

private theorem refused_aux (h : Ready m s q) (budget : PlanAt m q.plan b)
    {mid : Memory} (ret : Returning m s n last mid) (sz : mid.blocks.size = m.blocks.size+12)
    (error : mid.blocks[m.blocks.size+11]? = some (some (Dynamic.Rollback.errorBlock 71)))
    (holes : ∀ j, m.blocks.size+3 ≤ j → j < m.blocks.size+11 → mid.blocks[j]? = some none)
    (keep : ∀ j, j < m.blocks.size → mid.blocks[j]? = (frame m s n last).blocks[j]?) :
    let out := close m mid
    out.scopes = m.scopes ∧ out.blocks.size = m.blocks.size+12 ∧
    out.blocks[m.blocks.size+11]? = some (some (Dynamic.Rollback.errorBlock 71)) ∧
    (∀ j, m.blocks.size ≤ j → j < m.blocks.size+11 → out.blocks[j]? = some none) ∧
    (∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]?) ∧
    Ready out s q ∧ PlanAt out q.plan b := by
  intro out
  have old (j : Nat) (lt : j < m.blocks.size) : out.blocks[j]? = m.blocks[j]? :=
    close_kept lt (keep j lt)
  refine ⟨rfl,close_size.trans sz,(close_other (.inr (by omega))).trans error,?_,old,
    h.extend old h.runtime,budget.transport (fun _ _ => old _) h.runtime⟩
  intro j lo hi
  rcases Nat.lt_or_ge j (m.blocks.size+3) with lt|ge
  · exact ret.dead lo lt
  · exact ret.preserves (holes _ ge hi)

private theorem failed_spec (g : Growth) :
    g.exception.blocks.size = g.f.bs.size+9 ∧
    g.exception.blocks[g.f.bs.size+8]? = some (some (Dynamic.Rollback.errorBlock 71)) ∧
    (∀ j, g.f.bs.size ≤ j → j < g.f.bs.size+8 → g.exception.blocks[j]? = some none) ∧
    (∀ j, j < g.f.bs.size → g.exception.blocks[j]? = g.f.bs[j]?) := by
  have eq : g.exception.blocks = g.failed.blocks := rfl
  rw [eq]
  exact ⟨by simp [Growth.failed,Dynamic.install,Method.padded_size,Fresh.before],
    g.failed_last,fun _ => Growth.failed_hole,fun _ => Growth.failed_prior⟩

theorem refused_post (h : Ready m s q) (budget : PlanAt m q.plan b)
    (n : Nat) (last : Addr) :
    let out := refused m s q n last
    out.scopes = m.scopes ∧ out.blocks.size = m.blocks.size+12 ∧
    out.blocks[m.blocks.size+11]? = some (some (Dynamic.Rollback.errorBlock 71)) ∧
    (∀ j, m.blocks.size ≤ j → j < m.blocks.size+11 → out.blocks[j]? = some none) ∧
    (∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]?) ∧
    Ready out s q ∧ PlanAt out q.plan b := by
  have spec := failed_spec (temp m s q n last)
  rw [temp_size] at spec
  obtain ⟨sz,err,holes,keep⟩ := spec
  have ret : Returning m s n last (temp m s q n last).exception :=
    returning h.runtime rfl (fun j _ lt => keep j lt)
  exact refused_aux h budget ret sz err holes (fun j lt => keep j (by omega))

theorem copy_prefix (link : Header.Linked library p) (h : Ready m s q)
    (budget : PlanAt m q.plan b) (legal : b.Legal) (ok : b.allocations ≠ 0)
    (pos : 0 < n) (le : n ≤ limit) (space : q.size ≤ n)
    (hd : gather order stack = ([.ptr s.loc,.num n,.ptr last],vs))
    (ordinary : Object.Ordinary k) (safe : ∀ j, escapesCleanup (Catch.object j) k = false)
    (room : m.blocks.size+7*q.size+14 ≤ 2^31) :
    let g := temp m s q n last
    Scan.Run p (.live (.invoke i growName order :: k) stack m) (prepared g b) s q g.f.site g.state
      (g.f.bs.size+9) (b.spend .allocation) (tail k) vs := by
  intro g
  have hp : PlanAt g.f.before g.r b := temp_plan budget
  have sz : g.f.bs.size = m.blocks.size+3 := temp_size
  have free : (prepared g b).blocks.size + 7*(q.size-g.state.size)+1 ≤ 2^31 := by
    rw [prepare_size hp]; omega
  have loop := Scan.loop (vs := vs) (k := tail k) link (seed h budget legal pos le space last)
    (fun _ _ => ordinary _ _) safe free
  exact loop.lead ((enter link h hd ordinary (by omega)).trans
    (prepare (k := loopCode k) link h budget (by omega) legal ok le (fun _ _ => ordinary _ _)))

abbrev idx (g : Growth) := g.f.bs.size+9

structure Frontier (g : Growth) (m : Memory) (v : Mini.State) (d : Nat) : Prop where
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

variable {m out : Memory} {s : Site} {q v : Mini.State} {g : Growth} {j a d : Nat}
  {b c : Budget} {n : Nat} {last : Addr}

theorem prepare_retired (h : PlanAt g.f.before g.r b)
    (lo : g.f.bs.size+5 ≤ j) (hi : j < g.table) : (prepared g b).blocks[j]? = some none := by
  have lt : j < (g.result b).blocks.size := by
    rw [Growth.result_size h]
    unfold Growth.table at hi
    omega
  exact (prepare_prior lt).trans ((Growth.created h).retired j lo hi)

theorem Frontier.of_progress (h : PlanAt g.f.before g.r b) (pos : 0 < g.cap)
    (step : Scan.Progress (prepared g b) m s q g.f.site g.state v (idx g) c a d)
    (shared : q.plan = g.r) : Frontier g m v d := by
  have sz := prepare_size h
  have old (j : Nat) (lt : j < g.f.bs.size) (no : ¬g.r.owns j) :
      ¬Scan.writes g.f.site g.state (idx g) j := by
    rintro ((temp|plan)|eq)
    · exact Nat.not_le_of_lt lt (bounds temp).1
    · exact no plan
    · unfold idx at eq; omega
  have count : v.size = a := by simpa [Growth.state,Mini.State.size] using step.size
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

end Theseus.Applications.Rebuild
