import Theseus.Library.Mini.GrowSeed

/-! Enter the linked method, stop the failed temporary constructor or
run the copy loop. The exception site is above the three value parameters.
After propagation only the exception block is live there. -/
namespace Theseus.Library.Mini.Grow
open Logic Logic.Indexed

def tail (k : Code) : Code :=
  .exec Source.growLast :: .exec Source.growSelf :: .exec Source.growAssign ::
  .leave :: .endCall growName .void :: k

def loopCode (k : Code) := Instr.exec Source.copyLoop :: tail k

def refused (m : Memory) (s : Site) (q : State) (n : Nat) (last : Addr) :=
  close m (temp m s q n last).exception

variable {m : Memory} {s : Site} {n j : Nat} {last : Addr} {b : Budget} {q : State}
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
