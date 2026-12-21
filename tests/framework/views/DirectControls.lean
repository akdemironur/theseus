import DirectQueueLink
import DirectUniqueLink

/-! Keep one typed hole in each application. Require both the partial
    application and the incompatible rule to fail before filling that hole. -/
namespace Theseus.Tests.DirectControls
open Logic

section
open Library.Queue

theorem pop : VerifiedMain clientA (· = 0) (fun _ => False) := by
  have pending : Pop clientA concrete → VerifiedMain clientA (· = 0) (fun _ => False) :=
    fun rule => DirectQueue.callA (V := concrete) rfl (construct_spec linkA)
      (push_spec linkA) rule (size_spec linkA) (destroy_spec clientA)
  fail_if_success exact pending
  fail_if_success exact pending (push_spec linkA)
  exact pending (pop_spec linkA)

theorem borrow : VerifiedMain clientB (· = 20) (fun _ => False) := by
  have pending : Destroy clientB concrete → VerifiedMain clientB (· = 20) (fun _ => False) :=
    DirectQueue.callB (V := concrete) rfl (construct_spec linkB)
      (push_spec linkB) (pop_spec linkB) (size_spec linkB)
  fail_if_success exact pending
  fail_if_success exact pending (destroy_spec clientA)
  exact pending (destroy_spec clientB)

end

section
open Library.Unique

theorem assign : VerifiedMain programA (· = 42) (fun _ => False) := by
  have pending : Assign programA concrete → VerifiedMain programA (· = 42) (fun _ => False) :=
    fun rule => DirectUnique.callA (V := concrete) entryA (empty_spec linkA) (adopt_spec linkA)
      (move_spec linkA) (get_spec linkA) (release_spec linkA) (reset_spec linkA)
      rule (self_spec linkA) (destroy_spec linkA)
  fail_if_success exact pending
  fail_if_success exact pending (self_spec linkA)
  exact pending (assign_spec linkA)

theorem cleanup : VerifiedMain programB (· = 20) (fun _ => False) := by
  have pending : Destroy programB concrete → VerifiedMain programB (· = 20) (fun _ => False) :=
    DirectUnique.callB (V := concrete) entryB (empty_spec linkB) (adopt_spec linkB)
      (move_spec linkB) (get_spec linkB) (release_spec linkB) (reset_spec linkB)
      (assign_spec linkB) (self_spec linkB)
  fail_if_success exact pending
  fail_if_success exact pending (destroy_spec linkA)
  exact pending (destroy_spec linkB)

end

#print axioms pop
#print axioms borrow
#print axioms assign
#print axioms cleanup

end Theseus.Tests.DirectControls
