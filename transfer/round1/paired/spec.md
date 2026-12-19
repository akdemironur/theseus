# Redeeming a ticket after two observations

This self-authored application follows the v1 interface freeze. It uses
the first Lag and Ticket candidates with no modification to either.
The only joint interface fact is that the two inventories are disjoint.
The umbrella puts Lag before Ticket for one header prefix. The proof
must use both linked providers. No assumption about fields or machine
addresses belongs in the caller.

A redemption requires both a full two-sample window and an occupied
ticket. With either missing, reject the request and leave both objects
unchanged until scope exit. Otherwise cancel the ticket. Report success
only if the ticket is now vacant and the window is still ready. The
window never owns the ticket. Either destruction order must respect the
independent slot and allocation inventories.

The fixed caller sees a short window after sample 7, then a full window
after sample 23. It must return 73. A report of 2 would contradict the
precondition test and 3 would contradict the final observation. In order
of acquisition the allocations are the first sample, ticket and second
sample. Cancellation releases the ticket before either sample. The
window releases the first sample then the second. The ticket destructor
has nothing left to release. The final live allocation set is empty.
The fixed caller starts at one reserved slot and needs 4 + 3 to construct,
two sample charges of 4, ticket charges of 4 and 2, five observations
and two destructors. The predicted final block count is 29.

The generated callers vary both construction orders, a missing ticket,
a short or ready window, eviction, short-circuit order and separate
guards. A rejected redemption returns 13. A successful one returns the
input payload plus 81. A return of 239 indicates a failed recovery check.
The success and rejection branches run with live objects.

All payloads are small nonnegative signed integers. All calls are
sequenced by statements or short-circuit evaluation. Each receiver and
argument has no competing writes. As for the component specifications,
assume sufficient storage, successful allocation and the pinned target.
No native observation exercises exhaustion, invalid access or an
uninitialized read. An exact result requires both a linked verification
and an independent witness.
