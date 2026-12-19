import Theseus.Library.Mini.Commit
import Theseus.Library.Mini.CopyExit
import Theseus.Library.Mini.DestroyRules

/-! After assignment the temporary no longer owns the table. Scope
cleanup removes the index and the empty object but leaves all storage
published to the receiver live. -/
namespace Theseus.Library.Mini.Transfer.Commit
open Logic Logic.Indexed Theseus.Library.Dynamic

def locals (t : Site) (j i : Nat) := j = i ∨ t.owns i
def touched (t : Site) (j : Nat) (r : Plan) (i : Nat) := locals t j i ∨ r.owns i

variable {p : Program} {m out : Memory} {s t : Site} {q v : State} {r : Plan}
  {b : Budget} {k : Code} {vs : Stack} {sc : Scope} {rest : List Scope}
  {j : Nat} {block : Block}

private theorem scope_effect (rt : m.constantFloor = none)
    (count : m.blocks[j]? = some (some block))
    (delta : Reclaim (released m j) out 2 ((State.empty r).touches t) ((State.empty r).owns t)) :
    Reclaim m out 2 (touched t j r) (locals t j) := by
  have first : Reclaim m (released m j) 0 (touched t j r) (Eq j) := by
    refine ⟨rfl,rt,released_size _ _,?_,?_,?_,?_⟩
    · intro a lo hi
      rw [released_size] at hi
      omega
    · intro a dead
      by_cases eq : a = j
      · rw [eq]; exact released_at count
      exact (released_other m eq).trans dead
    · rintro _ rfl
      exact released_at count
    · exact fun _ _ no => released_other m (fun eq => no (.inl (.inl eq.symm)))
  have second : Reclaim (released m j) out 2 (touched t j r) t.owns := by
    refine delta.mono ?_ (fun _ own => .inl own)
    rintro i ((hit|⟨nz,_⟩|⟨_,mem,_⟩)|pl)
    · exact .inl (.inr hit)
    · exact (nz rfl).elim
    · cases mem
    · exact .inr pl
  exact first.trans second

theorem cleanup (link : Header.Linked library p)
    (tmp : Ready m t (State.empty r)) (budget : PlanAt m r b) (legal : b.Legal)
    (scope : Copy.ScopeOf m t j) (free : ¬t.owns j) (external : ¬r.owns j)
    (simple : ScalarExit.Simple block) (nz : j ≠ 0) (count : m.blocks[j]? = some (some block))
    (space : m.blocks.size+2 ≤ 2^31) :
    ∃ out, Segment p (.live (.leave :: k) vs m) (.live (.expire :: k) vs out) [t.entry] ∧
      Reclaim m out 2 (touched t j r) (locals t j) ∧ PlanAt out r b := by
  let tail := Instr.expire :: k
  have order := Copy.actions_live scope count simple.2.2.1 tmp
    (fun eq => free (by rw [eq];simp [Site.owns]))
  have beginScope : To p (.live (.leave :: k) vs m)
      (.live (.destroy "" (.loc ⟨j,0⟩) :: .destroy dtorName (.loc t.loc) :: tail) vs m) := by
    refine Segment.one ?_ rfl
    change [Theseus.State.live (cleanupCode m ++ k) vs m] = _
    simp [cleanupCode,order,tail]
  have leave := ScalarExit.destroy (p := p) (k := .destroy dtorName (.loc t.loc) :: tail)
    (vs := vs) simple nz count
  have kept : Ready (released m j) t (State.empty r) :=
    tmp.transport (fun a hit _ => released_other _ (by
      rintro rfl
      rcases hit with (own|⟨nz,_⟩|⟨_,mem,_⟩)|pl
      · exact free own
      · exact nz rfl
      · cases mem
      · exact external pl)) tmp.runtime
  have plan : PlanAt (released m j) r b :=
    budget.transport (fun _ own _ => released_other _ (by rintro rfl; exact external own)) tmp.runtime
  obtain ⟨out,run,effect,after⟩ := Mini.destroy (k := tail) (vs := vs) link kept plan legal
    (by rw [released_size]; exact space)
  exact ⟨out,beginScope.trans (leave.trans run),scope_effect tmp.runtime count effect,after⟩

end Theseus.Library.Mini.Transfer.Commit
