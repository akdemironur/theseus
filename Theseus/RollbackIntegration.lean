import Theseus.RollbackOwner
import Theseus.EpisodeExample

/-! The unrestricted certificate, concrete construction, body checks and
structural theorem all concern the same initial states and observations.
In particular the protected-slot restriction is witnessed by actual edits. -/

namespace Theseus.RollbackExample
open RollbackTrace

private theorem protected_leaves : ∀ t ∈ [first, last], held t.addr.block := by
  simp [held, first, last]

/-- Check the two concrete machine transitions independently of the
construction invariant, which will force the order of their output. -/
theorem dispatch (escape : Bool) (mode : Policy) :
    Steps (program escape) mode 2
      (.live (.propagate thrown :: guardCode escape) [] (atFailure escape))
      (.live ([last.instr, first.instr, .endObject (.loc parent), .propagate thrown] ++
        continuation escape) [] (atFailure escape)) := by
  refine .cons (.unwindCleanup ((guard_present escape).scan thrown))
    (.cons .destroyMembers ?_)
  have actions : (atFailure escape).memberActions (.loc parent) =
      [(last.dtor, .loc last.addr), (first.dtor, .loc first.addr)] := by
    cases escape <;> checkpoint_rfl
  rw [actions]
  exact .refl

/-- The general invariant instantiated on the executable checkpoints.
It supplies a reachable live prestate for each actual entry. -/
theorem from_initial (escape : Bool) (mode : Policy) :
    let p := program escape
    let finish := atStep p (if escape then 83 else 113)
    ∃ seen, Walk p mode (initial p)
          ([.adopted first, .adopted last] ++ seen.map Event.entered) finish ∧
        Entries p mode (atStep p 64) seen finish ∧
        Consumed [last, first] seen (afterEpisode escape) ∧
        (seen.map (fun t => t.addr.block)).Nodup ∧ ∀ t ∈ seen, t ∈ [first, last] := by
  obtain ⟨seen, walk, entries, consumed, unique, subset⟩ :=
    (constructed escape mode).execution (guard_present escape) (by simp)
      protected_leaves (dispatch escape mode) (episode escape mode)
  have whole := (initial_walk escape mode).trans walk
  rw [episode_endpoint] at whole entries
  dsimp only
  rw [scheduled]
  exact ⟨seen, whole, entries, consumed, unique, subset⟩

/-- Successful cleanup releases the same constructing owner that received
the adoptions, after both destructor bodies have run. -/
theorem same_owner (mode : Policy) :
    ∃ before dead : Memory,
      before.blocks[parent.block]? = some (some (ownerAtStart false)) ∧
      Walk (program false) mode (initial (program false)) (expected false)
        (.live (.endObject (.loc parent) :: .propagate thrown :: continuation false)
          [] before) ∧
      before.finishDestruction (.loc parent) = dead ∧ afterEpisode false = some dead := by
  have run := episode false mode
  let dead := (afterEpisode false).getD default
  have value : afterEpisode false = some dead := rfl
  rw [value] at run
  obtain ⟨before, root, walk, eq⟩ :=
    (constructed false mode).owner_preserved (guard_present false) (by simp)
      (held := held) (by simp [held, parent]) protected_leaves (dispatch false mode) run
  exact ⟨before, dead, root, (initial_walk false mode).trans walk, eq, value⟩

/-- The terminal prefix contains the first dispatch only. Even a prefix
of length two would satisfy the abstract escape rule, so we use the
independent all-path certificate to exclude that possibility here. -/
theorem exact_entries (escape : Bool) :
    Entries (program escape) .all (atStep (program escape) 64)
      (if escape then [last] else [last, first])
      (atStep (program escape) (if escape then 83 else 113)) := by
  obtain ⟨seen, walk, entries, consumed, _, _⟩ := from_initial escape .all
  cases escape with
  | false =>
    have order : seen = [last, first] := consumed
    exact order ▸ entries
  | true =>
    rw [← episode_endpoint] at walk
    have eq := ((exact true _ _).mp walk).1
    have order : seen = [last] := by
      simp [expected] at eq
      cases seen with
      | nil => contradiction
      | cons x xs =>
        simp only [List.cons.injEq] at eq
        rw [eq.1, eq.2]
    exact order ▸ entries

end Theseus.RollbackExample
