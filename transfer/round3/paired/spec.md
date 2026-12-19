# Channel aggregation

This self-authored application was selected after the third engine freeze.
It uses the public PairFold and Interlock operations. Two independent
channels can each be available or revoked. The result for two available
channels is the sum of the two samples. With exactly one channel report a
fallback sample. Return zero when both are unavailable.

Compute the ordinary aggregate first. The first short-circuit decision
can return it immediately. Otherwise close a new partial pair with zero.
A second decision selects the fallback or an outage. In contrast to the
earlier pricing decision, there are two independent lifetime histories,
two separate decision sites and three service levels. Neither gate needs
to read the stored tags or the pending sample. The fixed caller interleaves
acquisition and sampling, conflicts on the first gate and returns 19.
The oracle counts unmatched histories and indexes a table of results
without inspecting a C++ statement. All generated samples are at most
119 and all native results at most 238.

Use the same successful allocation and slot requirements as the public
contracts. Calls are sequenced. The two interlocks are distinct even if
tags agree. A conflict retires both identities on its own channel.
Live registrations retire in reverse declaration order on every return.
Charge only queries on the evaluated paths, including both short-circuit
decisions when reached. The implementation proof and witness are
separate from the open application proof.
