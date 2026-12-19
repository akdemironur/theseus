import Theseus.Library.Unique.Release
import Theseus.Library.Unique.Reset

open Theseus Theseus.Logic Theseus.Library.Unique

variable {p : Program} {m : Memory} {s : Site} {j : Nat} {i : Info} {vs : Stack}

-- Release returns the exact allocation identity, empties the object
-- and leaves the target alive in the caller.
example (link : Header.Linked library p) (h : Ready m s (some j))
    (room : m.blocks.size + 2 ≤ 2^31) :
    To p (.live [.invoke i releaseName [0]] (.ptr s.loc :: vs) m)
      (.live [] (.ptr ⟨j,0⟩ :: vs) (releaseMem m s (some j))) ∧
    Ready (releaseMem m s (some j)) s none ∧
    Target (releaseMem m s (some j)) (some j) := by
  refine ⟨release link h ?_ rfl room,release_ready h,h.target.transport ?_⟩
  · rfl
  intro k eq lt
  exact (release_post h).other _ lt (fun e => h.not_owned _ (.inr e) eq) (by simp)

-- Resetting an owner to null leaves no live allocation to delete again.
example (h : Ready m s (some j)) :
    Ready (resetMem m s (some j) none) s none ∧
    (resetMem m s (some j) none).blocks[j]? = some none :=
  ⟨reset_ready h trivial (by simp),(reset_post h none).freed j rfl⟩

-- Re-adopting that same address after deleting it requires evidence
-- contradicted by the machine's post-state.
example (h : Ready m s (some j)) : ¬ Ready (resetMem m s (some j) (some j)) s (some j) := by
  intro invalid
  obtain ⟨_,a,_⟩ := invalid.target
  have bad := a.present
  rw [(reset_post h (some j)).freed j rfl] at bad
  cases bad
