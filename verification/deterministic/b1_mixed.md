# Choosing operations and composing providers

[Operation selection](b1_operators.py) holds the surrounding proof fixed
while changing where its operation records come from. [Composition](b1_mixed.py)
compares explicit arguments with a provider or registered selection.
The positive module comes first. Installation, observations and dependency
checks have distinct modules. Older proof bodies colocated with definitions
are checked by following dependencies, including opaque ones.

## Operation records

Search fixes raw and cursor dispatch and checks the same three clients.
A changed read selects the wrong signedness. The comparison tests both
orders of ordinary inequality and a changed conversion. Count fixes raw
and object selection and changes the source of `Operations` at both the
implementation and call stack. It reaches `CountStack.currentReached`
with four calls. Independent expression and call witnesses are separate.
This endpoint supplies no whole-program result for Count.

## Linked providers

The combined caller takes either explicit proofs or one record indexed
by lifetime. The proof covers the sender, receiver, asset and preexisting
blocks. Live ownership preserves slot zero before transfer. At exit,
unchanged liveness reconstructs the dead-slot condition. Both include
orders give 7 with 19 slots and the required destructor events. The
record describes these two public contracts. No general table synthesis
is inferred. Controls test incompatible covers, the wrong receiver tag,
a missing owner and use of a private provider at the open boundary.

For the list client the explicit proof selects three constructors and a
push. Both proofs automate later queries, branches and cleanup with the
same tagged ledger. The installed result is 42. The duplicated-provider
test requires automatic startup to fail before removing the duplicate.

## Development costs

The columns count lexical tokens in the measured positive Lean module
and the full source inventory respectively. The second inventory charges
originals, translated inputs, support, checks and generated text. Each
row represents a separate projection. Inputs shared between projections
are charged in each.

| Site | Explicit input | Compared input | Explicit all | Compared all | Reports |
|---|---:|---:|---:|---:|---:|
| Search, dictionary | 1214 | 772 | 556244 | 555756 | 46 |
| Count, dictionary | 1050 | 564 | 455223 | 454649 | 32 |
| Combined, provider | 2818 | 2824 | 785437 | 785523 | 42 |
| Mixed list, registered | 400 | 141 | 601791 | 601532 | 26 |

The dictionary saves 442 and 486 input tokens. The provider costs six
more in the combined proof. Registered selection saves 259 for the
list. Eight projections elaborated and replayed 32 named modules with
146 assumption reports. These development checks use prepared support
and establish no timing comparison.

Run `python3 -IB -W error verification/deterministic/test_b1_mixed.py -v`
for seven process-free tests. The [resolver](b1_resolver.md) binds four
serial slots per row. The [projection adapter](b1_projection.py) checks
the reviewed source inventory and the independent receipts.
