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

theorem many_client {p : Program} (source : LoopMainSyntax p "bump_many" 38 2) (loop : ManySpec p) :
    VerifiedMain p (fun z => z = 42) (fun _ => False) := by
  obtain ⟨d, code, fn, initialX, count⟩ := source
  cpp_apply (counted_main (z := 40) code)
  · cpp_range
  · cpp_range
  · rw [fn, initialX, count]
    cpp_apply (loop 38 2) <;> cpp_range
  · cpp_range
  · omega

end Theseus.Logic
