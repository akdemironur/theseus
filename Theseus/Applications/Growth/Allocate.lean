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

abbrev Frontier := Prefix.Frontier Scan.names.cursor

variable {m out : Memory} {s : Site} {q v : Mini.State} {g : Growth} {j a d : Nat}
  {b c : Budget} {n : Nat} {last : Addr}

theorem prepare_retired (h : PlanAt g.f.before g.r b)
    (lo : g.f.bs.size+5 ≤ j) (hi : j < g.table) : (prepared g b).blocks[j]? = some none :=
  Prefix.prepare_retired (cursor := Scan.names.cursor) h lo hi

theorem Frontier.of_progress (h : PlanAt g.f.before g.r b) (pos : 0 < g.cap)
    (step : Scan.Progress (prepared g b) m s q g.f.site g.state v (idx g) c a d)
    (shared : q.plan = g.r) : Frontier g m v d :=
  Prefix.Frontier.of_progress (tmp := Scan.names.tmp) h pos step shared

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

end Theseus.Applications.Rebuild
