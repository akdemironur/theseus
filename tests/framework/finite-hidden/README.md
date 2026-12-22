# A stack client without a representation

The [C++ caller](../finite/client.cpp) owns an integer initialized to zero.
After opening the stack it pushes zero and one, attempts a third push,
reads the size, pops three times and closes the stack. The replies
contribute to a return value of **20,120,111**. The [six operations](../finite/stack.hpp)
use this integer for the size marker and the stack contents.

## What the client can use

[StackContract](StackContract.lean) describes the public list, operation
keys, initial storage, results, releases and boundary behavior. The client
gets a projected entry block, a matching initial state and
`Hidden contract p`. This last premise quantifies over **one** state
inventory and encoding for the entire execution. Only the provider and
installation need [their actual definitions](StackRepresentation.lean).

[StackConsumer](StackConsumer.lean) gives the expected answer and invokes
`cpp_hidden_client using publicAPI`. The [tactic](HiddenClient.lean)
reads a reference call from the current continuation. It matches its
modeled ABI against the public actions, then uses the table's initial
membership and closure proofs to establish that each call applies.
After each call it contracts terms for the store, receiver and generation
by checked definitional equality. The rule covers one initialized local,
a create call, action calls with a single reference operand, a release and
a scalar return supported by the read rules. The search inspects at most
64 keys per lookup and 64 calls after construction including release.

[StackLibrary](StackLibrary.lean) takes the ordinary linked-header premise.
`cpp_verify finite using link` constructs proofs for all 36 transitions
over the seven represented states. The public caller cannot import this
module. [HiddenLink](HiddenLink.lean) checks coverage, installation and
actual entry dispatch, then passes the existential interface to the caller.
[HiddenOutcome](HiddenOutcome.lean) combines the installed proof with
the [independent witness](../finite-open/OpenWitness.lean) to classify
every outcome at this program.

## Beyond the fixed client

[Certified.publicSequences](HiddenSequences.lean) exposes the trace of
every finite operation word over the action alphabet, including the empty
word. There is no tactic budget in its quantifier. For canonical caller
storage with at most 2^31 blocks, it preserves the framed assertion, raw
cell at the same generation and final memory. It accounts for the returned
stack values, empty event word, fall-through and arbitrary continuation.
The statement of `Contract.Sequences` has no private code, state inventory,
installed model or provider. The proof projects the existing indexed
sequence theorem. This is a protocol on scalar caller storage. It has
no heap allocation or class destructor.

[StackIsolation](StackIsolation.lean) rejects an incompatible initial state
and checks import and declaration exclusions. If a full push were to claim
success, the same command would give 20,121,111. [HiddenControls](HiddenControls.lean)
refutes that contract at the actual program for **every** proposed inventory
and encoding using the independent witness. [StackCalls](StackCalls.lean)
inspects all nine live table projections only after installation.
[HiddenAudit](HiddenAudit.lean) checks dependencies, registered declarations,
the link and witness applications and 25 assumption reports. The permitted
assumptions are `propext`, `Classical.choice` and `Quot.sound` or subsets.

The final [joint inspection](../finite-rows/LinkedRows.lean) checks the
hidden provider's 36 proofs with the same row inspector used on the
[earlier provider](../finite-open/OpenProvider.lean). It derives answer
agreement by eliminating both exact classifications, requires both in
the dependency graph and checks that neither used the other provider or
client. A reflexivity proof of the numerical equality fails this audit.
Both branches share the same imported program, entry and witness.

## Reproduce

The [Phase 12 selector](../../../verification/deterministic/development/phases.md#project-the-entry-before-checking-the-client)
includes the two branches. From the repository root inspect the plan with

```sh
python3 -IB verification/deterministic/development/phases.py details 12 finite-open
```

For a Lean-only check after native import, continue in the Bash shell
from the [open stack instructions](../finite-open/README.md) with
[PublicEntry](../../../Theseus/Framework/PublicEntry.lean) also installed.
The generic installation rule needs its own copy of EntryLink without
OpenLink. The inspected application paths are kept separate.

```bash
h=tests/framework/finite-hidden
mkdir "$out"/{table,view,customer,representation,library,entryCore,bridge,install,inspection}
compile_module "$base" "$h" table HiddenTable
table="$out/table:$base"
compile_module "$table" "$h" view StackContract
view="$out/view:$table"
customer="$out/customer:$out/public:$view"
for m in HiddenClient StackConsumer StackIsolation; do
  compile_module "$customer" "$h" customer "$m"
done
compile_module "$view" "$h" representation StackRepresentation
library="$out/library:$out/header:$out/representation:$view"
compile_module "$library" "$h" library StackLibrary
cp "$out/link/EntryLink.olean" "$out/entryCore/"
compile_module "$out/entryCore:$table" "$h" bridge HiddenInstall
hidden="$out/install:$out/bridge:$out/entryCore:$out/program:$out/customer:$out/public:$library"
compile_module "$hidden" "$h" install HiddenLink
compile_module "$hidden:$out/witness" "$h" install HiddenOutcome
compile_module "$table" "$h" inspection HiddenSequences
compile_module "$hidden" "$h" inspection StackCalls
inspect="$out/inspection:$out/witness:$helpers:$hidden"
compile_module "$inspect" "$h" inspection HiddenControls
compile_module "$inspect" "$h" inspection HiddenAudit
LEAN_PATH="$inspect" leanchecker -v HiddenTable StackContract HiddenClient StackConsumer \
  StackIsolation StackRepresentation StackLibrary HiddenInstall HiddenLink HiddenOutcome \
  HiddenControls HiddenSequences StackCalls HiddenAudit
hiddenRoots="$out/inspection:$out/install:$out/bridge:$out/customer:$out/library"
hiddenRoots="$hiddenRoots:$out/representation:$out/view:$out/table"
```

Keep `hiddenRoots` for the [final row comparison](../../../verification/deterministic/finite-cost/rows.md#reproduction).
The [source accounting](../../../verification/deterministic/finite-cost/hidden.md)
charges the additional abstraction, full support and optional sequence
theorem separately. These are development results after iteration.
