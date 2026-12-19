import Theseus.Logic

/-! These caller proofs import neither implementation of bump. The syntax
evidence identifies two source functions, leaving all IDs and locations
abstract. The loop invariant owns x at the indicated value, and the count
at the remaining number of iterations. -/
namespace Theseus.Logic

theorem many_spec {p : Program} (source : LoopSyntax p "bump_many" "bump") (bump : BumpSpec p) :
    ManySpec p := by
  obtain ⟨d, code, fn, callee⟩ := source
  intro n k fits nonneg bound finish
  change CountEffect p (countedName "bump_many") n k (n+k)
  rw [← fn]
  cpp_loop (counted_loop code fits nonneg bound) invariant (fun r => n + k - r)
  · omega
  · omega
  · intro r within
    rw [callee, show n + k - (r : Int) = n + k - (↑(r+1) : Int) + 1 by omega]
    cpp_apply bump.applyAt
    · cpp_range
    · -- The next addition must not overflow, even at the last iteration.
      guard_target = n + k - (↑(r+1) : Int) < 2147483647
      cpp_range

/-- The count local is framed across the call. Its original value is
added to the new referent, so the return needs a second range check. -/
theorem many_client_at {p : Program} {n k : Int} (source : LoopMainSyntax p "bump_many" n k)
    (domain : Fits n ∧ 0 ≤ k ∧ k ≤ 2147483647 ∧ Fits (n+k) ∧ Fits (n+2*k))
    (loop : ManySpec p) :
    VerifiedMain p (fun z => z = n + 2*k) (fun _ => False) := by
  obtain ⟨d, code, fn, initialX, count⟩ := source
  cpp_apply (counted_main (z := n+k) code)
  · cpp_range
  · cpp_range
  · rw [fn, initialX, count]
    cpp_apply (loop n k) <;> cpp_range
  · cpp_range
  · omega

theorem many_client {p : Program} (source : LoopMainSyntax p "bump_many" 38 2) (loop : ManySpec p) :
    VerifiedMain p (fun z => z = 42) (fun _ => False) :=
  many_client_at source (by cpp_range) loop

end Theseus.Logic
