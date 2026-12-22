# Generated proofs on public development inputs

The [resolver](b1_resolver.md) assigns five serial commands to each
of fifteen proof profiles and one source profile. A full plan needs the generator controls, revision and build
seal, all fixed checks, a separately authenticated opening and the
aggregate. No child selects its seed or decides acceptance.

| Profile | Input and proposition | Handwritten basis |
|---|---|---|
| [pure](b1_mode_pure.py) | A reference operation, the returned value and resulting cell. Both must fit the target bounds. | The public linear certificate, its symbolic application and caller. |
| [loops](b1_mode_search.py) | A cursor query on a four-element signed array with an exterior frame. The actual invocation pays for the last guard. | The public joint loop laws, loan and client rules. |
| [algorithms](b1_mode_search.py) | Cursor queries varying signedness, capacity and raw or object iteration. The link checks the selected declaration, iterator operations, result and slot charge. | The public seek schema, instances, operational runs and client rules. |
| [refinement](b1_mode_refinement.py) | Move-only integer owners, including self-assignment and equal payloads at distinct allocations. | Getter synthesis under the checked view, assignment rules, loan closure and owner implementation. |
| [protocol](b1_mode_protocol.py) | Two FIFO workers, reachable sizes and their exact return events. | Queue method laws, indexed histories, protected calls and scheduler witnesses. |
| [invocation](b1_mode_invocation.py) | Bounded queue with a priming push and a generated continuation. | Circular view, open push contract, installation and sibling laws. |
| [views](b1_mode_views.py) | Two disjoint lists with reversed allocation order, distinct output and successful allocations. | Recursive description, segment operations and structural reverse. |
| [specification](b1_mode_specification.py) | A debit through an integer reference with two policies and two guard spellings. | Public reference update, caller interface and typed specification checks. |
| [synthesis](b1_mode_synthesis.py) | Two live lists with empty pop, optional clear and reuse, one or two reversals and successful pop. | Auxiliary equality discovery, segment and reverse laws, allocation trace. |
| [spatial](b1_mode_spatial.py) | Two live lists, conditional pop and restoration of borrowed resources. | Guarded pop rules, two restoring implications and list implementation. |
| [adapters](b1_mode_adapters.py) | A circular queue, empty pop, prime and a continuation with accepted and refused operations. | Public operation laws, view and two distinct client procedures. |
| [reconstruction](b1_mode_reconstruction.py) | Guarded reads after a move, with four to six ownership splits. | Join rules, split certificate, explicit last leaf and provider proof. |
| [lifetime](b1_mode_lifetime.py) | Replace a live owner, readopt, throw an integer and catch it after destruction. | Destruction and ownership laws, cleanup projection and automatic caller. |
| [composition](b1_mode_composition.py) | Two lists and a relocated owner, with one or two insertions on either list. | Open client, both installations, linked main and a disposal witness. |
| [lowering](b1_mode_lowering.py) | An actual call to one of two translated loops with a varied argument. | Typed projection, declaration bindings and exact call intervals. |
| [incremental](b1_mode_incremental.py) | One return edit keeps the first assignment intact. | Prior rule, revalidated assignment and changed suffix. |

All sixteen count as assisted. The generator reuses public Lean source,
including mathematical proofs. It emits the query, instantiation,
caller, link, independent outcome witness and checks. The caller cannot
import the implementation. Search checks the single application of
`caller` to `implementation` after eta reduction of the argument.
This accommodates Lean exposing implicit arguments. The audit checks
the provider name even if a second theorem proves the same proposition.

[The controller](b1_modes.py) pins predictions before any observations,
imports and reads back the actual translation, builds each proof with
only the specified earlier modules visible, then requires interpreter,
bounded exploration and native observations. The latter are comparisons.
The correctness argument comes from the linked proof. The reader also
reconstructs generated text, command order, assumptions, artifact digests
and replay inventory. A failed prefix cannot open the next stage.
A verified prefix always returns zero acceptance credits.

## Development checks

From the project root run

```sh
python3 -IB -W error verification/deterministic/test_b1_modes.py -v
python3 -IB -W error verification/deterministic/test_b1_mode_protocol.py -v
python3 -IB -W error verification/deterministic/test_b1_mode_invocation.py -v
python3 -IB -W error verification/deterministic/test_b1_mode_specification.py -v
python3 -IB -W error verification/deterministic/test_b1_mode_spatial.py -v
python3 -IB -W error verification/deterministic/test_b1_mode_reconstruction.py -v
python3 -IB -W error verification/deterministic/test_b1_mode_last.py -v
```

The original 17 tests use synthetic events and cover 12,000 public oracle checks.
Four more tests cover 192 ownership and 2,016 FIFO inputs.
Four additional tests use 1,536 queue and 144 list coordinates.
Six more tests cover 532 debit combinations and 144 list variants,
including 16 changes to transcripts and results.
Seven more tests cover 144 guarded list and 1,536 queue inputs and
14 corrupt records. Seven tests cover 144 guard and 144 lifetime inputs
with 15 changes to otherwise valid records. Six more tests check the
final three profiles including typed input and cross-revision controls.
Changing flags, proof inputs, logs, observations, receipts or redraws
exercises the reader without launching a campaign.

A separate targeted elaboration used `PROFILES[mode].generate(EDGES[i])`,
`translate` and `compile_roles` on 43 public coordinates. Each source
was written by the importer and read back. Each role was compiled with
`lean -j1 -DElab.async=false -DmaxHeartbeats=4000000 -DmaxRecDepth=32768`.
The named module set in `ORDER` was checked by `leanchecker -v` and
`scripts/ReplayInventory.lean`. All 246 import sets matched the projection.

| Mode and edge | Input | Modules | Axiom reports | Rejected translation edits |
|---|---|---:|---:|---:|
| pure 0 | Post-increment through a reference | 7 | 16 | 2 |
| loops 8 | Repeated key in a nonempty interior range | 6 | 23 | 4 |
| loops 9 | Empty interior range | 6 | 23 | 4 |
| algorithms 7 | Unsigned object iterator | 6 | 20 | 4 |
| refinement 0 | Zero payload | 5 | 22 | 3 |
| refinement 2 | Three equal payloads, caught exception | 5 | 22 | 3 |
| protocol 0 | Two failed pops | 7 | 30 | 3 |
| protocol 2 | One push and one pop | 7 | 30 | 3 |
| protocol 5 | Six calls with four attainable final sizes | 7 | 30 | 3 |
| invocation 0 | Successful pop returns 5 | 5 | 15 | 3 |
| invocation 2 | Mixed calls including a failed pop, result 23 | 5 | 15 | 3 |
| invocation 7 | Full queue with a refused push, size 3 | 5 | 15 | 3 |
| views 0 | All payloads zero | 5 | 15 | 3 |
| views 1 | Different payloads and reuse, result 238 | 5 | 15 | 3 |
| views 3 | Equal payloads and reuse, result 42 | 5 | 15 | 3 |
| specification 0 | Debit 4 from 5 | 7 | 28 | 2 |
| specification 2 | Debit 3 from 5 | 7 | 28 | 2 |
| specification 5 | Exact payment, guard uses the next integer | 7 | 28 | 2 |
| specification 8 | Debit 7 from 2 | 7 | 28 | 2 |
| synthesis 0 | No clear, one reversal, result 17 | 5 | 18 | 3 |
| synthesis 1 | Double clear, one reversal, result 12 | 5 | 18 | 3 |
| synthesis 3 | Double clear, two reversals, result 254 | 5 | 18 | 3 |
| spatial 0 | Push A first, pop A, result 24 | 5 | 22 | 3 |
| spatial 2 | Push A first, pop B, result 242 | 5 | 22 | 3 |
| spatial 1 | Push B first, pop A, result 3 | 5 | 22 | 3 |
| adapters 0 | One place, nonempty pop returns 16 | 5 | 20 | 3 |
| adapters 3 | Three places, two refused pushes, final size 3 | 5 | 20 | 3 |
| adapters 1 | One place, refused push and repeated pops, final size 0 | 5 | 20 | 3 |
| reconstruction 0 | Four splits, result 7 | 5 | 15 | 3 |
| reconstruction 2 | Five splits, result 247 | 5 | 15 | 3 |
| reconstruction 3 | Six splits, result 95 | 5 | 15 | 3 |
| lifetime 0 | Explicit reset, result 1 | 5 | 17 | 3 |
| lifetime 1 | Retain through throw, result 21 | 5 | 17 | 3 |
| lifetime 5 | Self-move and transfer to fourth owner, result 248 | 5 | 17 | 3 |
| composition 0 | First list, one node, result 0 | 5 | 21 | 5 |
| composition 1 | Second list, one node, result 23 | 5 | 21 | 5 |
| composition 3 | Second list, two nodes, result 239 | 5 | 21 | 5 |
| lowering 0 | Sum 0 returns 0 in 74 steps | 7 | 23 | 4 |
| lowering 2 | Reference search for 1 reaches 6 in 282 steps | 7 | 23 | 4 |
| lowering 4 | Sum 14 returns 14 in 310 steps | 7 | 23 | 4 |
| lowering 5 | Sum 15 returns 14 in 318 steps | 7 | 23 | 4 |
| incremental 0 | Add 1 to 2, return edit changes 5 to 6 | 7 | 14 | 5 |
| incremental 3 | Reversed operands and another increment, 55 to 56 | 7 | 14 | 5 |

The four debit inputs were rechecked with the
[guard interpretation and all-path exclusion](../../tests/framework/specification/README.md#guard-evidence).
They use the same C++ translations and eight status queries. The two
additional axiom reports cover `atGuard` and `noChoice`. All 28 named
module checks and dependency inventories matched across those four inputs.

The first loops 8 audit incorrectly rejected an eta-expanded implementation.
After correction only Audit and Final needed elaboration for that case.
A separate link applying a theorem named `alternate` of exactly the right
type elaborated. Its unchanged audit failed with `different caller or provider`.
## Two new observation models

The owner model tracks acquisition and release by identity. Its audit
checks that the selected getter and both assignment laws are used by
the implementation. A witness checks the actual execution on the stated
allocation domain. Equal integer payloads alone cannot distinguish these
owners.

For FIFO the generator predicts the set of queue sizes by interleaving
the two scripts without changing each worker's order. The linked law
covers safety and indexed history for all supported paths and checks
the bill and final events conditional on a finishing path. Witnesses
show attainability. A separate scheduler runner imports the witness
with its dependencies, excluding the link. Exhaustive exploration of
the two-call cases at coordinates 0 and 2 produced exactly 6 and 10
distinct visible traces as predicted. The tested fixed schedules
appeared in those sets. The six-call case has four size witnesses and
no exhaustive trace claim.

## Queue installation and list order

The queue consumer invokes the open push specification. Installation
checks the four other methods in their declared order. The first
diagnostic reader expected the installation summary before the provider
list. Lean emitted the list first. After correcting the reader, the
first case kept the earlier program, consumer and installation outputs
with their recorded inputs. The remaining witness and audit passed.
The reader rejects reordered providers, changed declarations and extra
messages.

The list client allocates through B before A. It checks the result and
the identity of nodes acquired and released. The theorem `staleWord`
evaluates the old allocation predicate on the new program in the kernel.
It returns false even for the two equal-payload inputs. The structural
provider is checked separately from the witness.

## Contract queries and auxiliary lemmas

Each debit audit checks eight records in order. They distinguish an
inconsistent domain, excluded input, permission, witnessed result,
unreachable branch with a reachable sibling, changed postcondition,
observational equivalence and a surviving input. The reader checks the
declaration key, branch location, query, contract, theorem and status.

In the list client, B is constructed first and A acquires the first node.
The link uses `cpp_aux` to discover an equality for both the reverse
operation and a segment split. The reader checks the normalized search
transcript and validates the variable heartbeat field separately. The
first audit failed because both Iris and Theseus exported `wp`.
Qualifying `Theseus.Logic.wp` in the witness exclusion list resolved the
ambiguity. All three cases passed with this audit.

## Guarded pop and queue laws

A conditional pop consumes a node of the selected list, restores the
output and the remaining list and keeps the other owner live. The
witness checks release order against both the first allocation and
the choice of receiver. The audit tracks both restoring implications
and the consuming step.

For the queue, `cpp_client` and `Client.verify` each prove the open
caller against the same public contract. The link assembles all five
laws and discharges both proofs. The reader requires two diagnostics
for the constructor, one with zero applicable laws and one with two.

## Reconstructing a guarded read

The initial client put `return *b.get();` inside a branch. Its last
leaf required a local evaluation preserving memory. The method spends a
slot, so the supplied split certificate could not solve that leaf. This
form remains unsupported by the recipe. The three successful programs
put a failure return under the negated guard and the read at function
scope. An intermediate audit correctly rejected the old dependency on
`Run.inner` and the final check requires `Run.ret` for these sources.

The recipe enumerates the reads actually reached under short circuiting.
It marks one leaf as manual and supplies the checked split there after
reconstruction. The audit counts each use, checks both operand orders
and rejects missing or duplicated resources.

A [separate public example](../../tests/framework/plan/returned/README.md) now
proves the inner dereference with its actual post-store and one spent
slot. It discovers the four split goals, checks the same rule on each
and closes the result without a manual leaf. The original generated
comparison here retains its earlier source, recipe and classification.

## Exception cleanup

The cleanup lemma records entry order, disposal of all covered blocks,
exactly one disposal of each owned live target and preservation of the
remaining frame. The public caller uses the frame consequence. The
destructor entry witness covers the fixed execution, including empty
owners. An independent allocation trace distinguishes retaining a value
through the throw from resetting it earlier. Safety and the normal result
are checked through the linked public operations.

## Composition, lowering and reuse

Each composition checks both installations under the actual prefix,
then links the public client and separately checks a disposal witness.
Each of the three included headers has its own stale read control.

For lowering, the generator uses the [independent reader](../../tests/framework/lowering/project.py)
on Clang's JSON tree. It checks both normalized digests, rejects a missing
cast and an unsupported statement, and compares the typed text with the
public preview. Import requires `--declarations`. Omitting this option in
the first development check left the declaration queries unbound.
`Entry.Complete` covers every permitted evaluation order at the extracted
call. The listed counts exclude the surrounding main. Main itself has
an independent execution witness. The two original loop bodies stay fixed.

For reuse, `Facts` is an independent import under `Campaign.prior`.
The old proof and assignment receipt cannot see the current program.
The current caller cannot see that proof. The link uses `Plan.Checked.use`
on the assignment and constructs the rest of the changed proof. Reading
the previous translation against the new C++ fails. Initial attempts
needed an explicit argument in the receipt projection, a separate prior
caller and narrower imports in the outcome witness. Kernel reuse here
does not measure time saved by an incremental build.

The last nine rows also gave the predicted result in the ordinary
interpreter, bounded exploration and 36 native checks with GCC and Clang
at `-O0` and `-O2` in C++20 mode. These targeted checks used the public
inputs above. Sampling, full campaign receipts and integrated approval
of the opening and aggregate remain separate.
