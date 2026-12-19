import Theseus.Library.Mini.RelocateExit

/-! Failure before any destructive move. The scope owns only the
temporary because the loop index has not yet been declared. Keep the
exception object alive across the complete reverse-order cleanup. -/
namespace Theseus.Library.Mini.Relocate
open Logic Logic.Indexed

variable {p : Program} {m mid out : Memory} {s t : Site} {q u : State} {b : Budget}
  {n j : Nat} {k : Code} {vs : Stack} {sc : Scope} {more : List Scope}

theorem error_prior (lt : j < mid.blocks.size) : (error mid).blocks[j]? = mid.blocks[j]? := by
  have h : j < (Method.padded mid 1).blocks.size := by rw [Method.padded_size];omega
  simp only [error,Dynamic.install,Array.getElem?_push,ite_eq_right (Nat.ne_of_lt h)]
  exact Object.holes_at lt 1

theorem error_size (mid : Memory) : (error mid).blocks.size = mid.blocks.size+2 := by
  simp [error,Dynamic.install,Method.padded_size]

theorem error_last (mid : Memory) :
    (error mid).blocks[mid.blocks.size+1]? = some (some (Dynamic.Rollback.errorBlock 71)) := by
  rw [← Method.padded_size (m := mid) (count := 1)]
  exact Dynamic.installed _ _

theorem only_temp (scope : mid.scopes = sc :: more) (owned : sc.owned = [t.root])
    (exits : sc.exits = [(dtorName,.loc t.loc)]) (h : Ready mid t u) :
    mid.actions = [(dtorName,.loc t.loc)] := by
  have obj : mid.blocks[t.root]? = some (some (t.header .live)) := h.layout.vector.direct.present
  have same : (Value.loc t.loc == Value.loc ⟨t.root,0⟩) = true := by
    change (t.root == t.root && (0 : Nat) == 0) = true
    simp
  simp only [Memory.actions,scope,owned,exits,List.filter_cons,show t.loc.block = t.root from rfl,obj]
  change Memory.interleaveExits [t.root] [(dtorName,.loc t.loc)] = _
  simp [Memory.interleaveExits,same]

theorem expire_temp (scope : out.scopes = sc :: more) (owned : sc.owned = [j])
    (dead : out.blocks[j]? = some none) :
    To p (.live (.expire :: k) vs out) (.live k vs ⟨out.blocks,more⟩) := by
  have empty (n : Nat) : Memory.retire n out.blocks j = out.blocks := by
    cases n <;> simp [Memory.retire,dead]
  have leave : out.leave = ⟨out.blocks,more⟩ := by
    simp [Memory.leave,scope,owned,dead,Memory.expire,empty]
  rw [← leave]
  exact Segment.one rfl rfl

abbrev Drop (m mid out : Memory) (u : State) :=
  Reclaim (error mid) out (2*u.size+2) (u.touches (site m)) (u.owns (site m))

theorem Frontier.drop (link : Header.Linked library p) (a : Frontier m mid s q u n b)
    (room : mid.blocks.size+2+2*u.size+2 ≤ 2^31) :
    let ex := Catch.object (mid.blocks.size+1)
    ∃ out, Segment p (.live (.propagate ex :: allocAgain :: moveCode k) vs (error mid))
      (.live (.propagate ex :: exit k) vs (strip m out)) ((site m).entry :: releases u.items) ∧
      Drop m mid out u ∧ PlanAt (strip m out) q.plan (counted (pay b (u.size+1)) u.items) := by
  intro ex
  let tail := Instr.expire :: .propagate ex :: exit k
  have tmp : Ready (error mid) (site m) u := a.tmp.extend (fun _ => error_prior) a.tmp.runtime
  have plan : PlanAt (error mid) u.plan (pay b (u.size+1)) := by
    rw [a.shared]
    exact a.plan.transport (fun _ _ => error_prior) a.tmp.runtime
  obtain ⟨out,run,step,paid⟩ := destroy (k := tail) (vs := vs) link tmp plan a.legal
    (by rwa [error_size])
  have owned : (temp m q n).f.scheduled.owned = [(site m).root] := by
    simp [temp,Fresh.scheduled,Memory.schedule,Fresh.named,Fresh.site,site,Site.loc]
  have order := only_temp (t := site m) (sc := (temp m q n).f.scheduled) (more := m.scopes)
    (show (error mid).scopes = _ from a.scope) owned rfl tmp
  have search : To p (.live (.propagate ex :: allocAgain :: moveCode k) vs (error mid))
      (.live (.leave :: .propagate ex :: exit k) vs (error mid)) := Segment.one rfl rfl
  have start : To p (.live (.leave :: .propagate ex :: exit k) vs (error mid))
      (.live (.destroy dtorName (.loc (site m).loc) :: tail) vs (error mid)) := by
    refine Segment.one ?_ rfl
    change [Theseus.State.live (cleanupCode (error mid) ++ .propagate ex :: exit k) vs (error mid)] = _
    simp [cleanupCode,order,tail]
  have dead := step.freed (site m).root (.inl (by simp [Site.owns]))
  have done := expire_temp (p := p) (k := .propagate ex :: exit k) (vs := vs)
    (step.scopes.trans a.scope) owned dead
  rw [a.shared] at paid
  exact ⟨out,by simpa [strip] using (search.trans start).trans (run.trans done),step,
    paid.leaveBlock a.base.ready.runtime⟩

end Theseus.Library.Mini.Relocate
