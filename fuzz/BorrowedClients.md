# Automatic clients with borrowed buffers

Import `Theseus.Framework.BorrowedMode` and expose the local contract as a
`Framework.Borrowed.Interface`. The public bridge in
`Theseus.Applications.QueuePublic` adapts `Queue.Spec` without opening the
concrete representation. For example, use `cpp_client` with an abstract view,
its specification, and the desired main result. `QueueCallerA` and
`QueueCallerB` also abstract the program by equating its initial state to
the checked source. `tests/framework/QueueOpen.lean` checks the exact
original open types. `QueueCallerLink` separately supplies the implementation
and the complete header links.

A family chooses the state type, storage width, construction cost, live
predicate and ownership. Prove `Build`, `Destroy` and a method rule for
every registered key. `Pass`, `Output` and `Query` expose the result, the
write footprint and the next state. Method matching checks a singleton
list of exact names for the selected argument form. The lexical lookup
identifies a physical location. `Select.perm` and `Wallet.perm` justify
extracting the receiver and any reference argument without losing the
remaining frame. `Separate` proves disjointness of records and their
entire backing allocations.

The automatic fragment covers a single main scope, multiple objects of
one protocol, zero-filled int arrays, literal int locals, an array decay
plus a length argument, checks of bool method results (including
short-circuit checks of output values), and final literal, observer or
local returns. The scalar output can be older or younger than a receiver.
Destructor calls follow the actual interleaved scope actions.
`Finish.object` recovers the borrowed slice and `Sweep.data` consumes the
remaining allocation and element tickets. `EmptyScope` also requires
absence of every physical block. Unresolved guards remain Lean goals,
including the expression site when available. Arbitrary branch targets,
loops, mixed protocols, default arguments and nested scopes need other
rules.

Run the deterministic interleaving and negative controls from a built tree
using `python3 fuzz/borrowed_clients.py --fixture`. This checks stale
source, stale translation, stale header, a wrong result, a missing method
and duplicate contracts. A witness independently refutes the wrong result.
The fixed source uses two arrays, two records and one shared scalar. Failed
pops preserve it before and after an unrelated successful call.

Ephyra is opt-in. For example, run

```
EPHYRA_SEED=591041 EPHYRA_TESTS=1 python3 fuzz/borrowed_clients.py --boundaries
EPHYRA_REPLAY=591041:0 EPHYRA_TESTS=0 python3 fuzz/borrowed_clients.py
```

Each directory retains the public input, independent FIFO predictions,
translation, proof, native observations, resource checks and audit logs.
The strict caller receives only the program, open specification and answer.
Count the provider as assisted. The runtime search uses the original
Queue budget of 10 million nodes and 2000 steps. During development two
four-call boundary inputs reached a smaller 500000-node cap even after
the initial output was reduced to zero. Those partial searches do not
count as completed comparisons.
