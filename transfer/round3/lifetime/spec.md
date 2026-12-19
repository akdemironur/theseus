# Interlock

This self-authored candidate was selected after the third freeze with
knowledge of both prior trials. It stores one exclusive registration.
A second request is a conflict, even for an equal tag. Revoke the
incumbent and roll back the candidate, leaving the interlock idle.
It can then accept a fresh request. Unlike Ticket's explicit clearing
or Deposit's value-based rejection, the conflict consumes two different
live allocation identities in a specified order. Echo had no provisional
object on its cancellation path. Here each successful allocation precedes
the status check, including on conflict.

An idle Interlock has no outstanding right. An active one owns a live
integer with the tag and a single disposal right. Each request accepts
any signed 32-bit tag. From idle, transfer the new identity to the object.
From active, retire the old identity, clear the field, then retire the
candidate. No pointer escapes. The observation preserves the exact state.
Destruction releases the surviving registration if present. Copying
and assignment are deleted. There is no transfer of a right to another
receiver. Each call preserves unrelated owners.

Require successful allocation, distinct receivers and a sufficient
slot budget. Charge three for construction, four for every request,
one for each query and one for destruction. In the public model the
fresh integer occupies the fourth issued slot. Histories have arbitrary
finite length within the memory bound. Uncaught exhaustion and failure
of allocation are outside this contract.

The independent oracle partitions the arrival sequence by owner.
Consecutive pairs release in arrival order at the second acquisition.
The last unmatched registrations retire in reverse declaration order.
The first fixed caller checks recovery after a conflict and accepts a
zero tag. The other interleaves two owners with equal tags and verifies
that a conflict on one does not cancel the other.
