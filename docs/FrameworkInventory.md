# Launch verification inventory

[The frozen snapshot](../verification/inventory.json) describes commit
`8772193d19f1f150ca49e62bc7a63001c370762a`. Use [the corresponding source tree](FrameworkSnapshots.md#reproduce-the-boundary)
at `509b0b6` for a fresh comparison. The [comparison protocol](FrameworkProtocol.md)
defines scoring and separates the [generated trials](../verification/draws.tsv).
The [selection](../verification/selection.py) is the short, editable source for
the task descriptions. Make any correction in a new round and keep the
original snapshot.

## What is counted

There are 180 evidence rows. Each has a primary capability, family, source
shape, domain and resource summary, input paths, qualified theorem names,
defining module paths and controls. The 238 distinct public theorem and
control names have SHA-256 digests of their full printed signatures in
[LogicSignatures.md](LogicSignatures.md). The authoritative predicates are
in the Lean sources. For example, the meaning of `Queue.Spec` includes the
whole definition in [Contract.lean](../Theseus/Library/Queue/Contract.lean).
A matching printout of the short type of `implementation` alone cannot check
a migration. The frozen tree fixes the predicates and their dependencies.

* 21 body rows include multi-operation interfaces. A bundle requires every
  listed theorem. Its members supply no extra weight.
* 28 source applications each have separate caller, final link, adequacy,
  witness and exact-outcome rows. Repeated open proofs and uses of
  [generic adequacy](../Theseus/Logic/WP.lean) are explicit. In the latter
  case, apply the general theorem to the linked proof for that application.
  The witness establishes existence. Only the proof from the initial state
  establishes finite-prefix safety.
* 14 cleanup rows, four history rows and one concurrent refinement row
  distinguish resource or protocol claims from return values. Read the
  actual conclusions and premises before reusing these results. A cleanup
  lemma may be conditional on reaching its live boundary. An event witness
  describes one execution. Neither establishes that all executions terminate.
* 29 rows are for development, 21 for matched comparison and 130 for
  preservation. The preservation gates include the links and witnesses of
  matched inputs. These checks do not create additional comparison draws.
  All launch examples were already known. The development inputs are the
  two award clients and the three Trial programs. The award variants share
  a shape. There are no transfer sources in this inventory.

The `controls` list points to the family checks reused across related
tasks. Some are direct refutations such as [the rejected queue answer](../Theseus/Library/Queue/Results.lean).
Others are exact equivalences that exclude any different answer. For example,
the Trial controls use the latter form. No additional negative test is
inferred from an equivalence. Keep the existing import rejections, dependency
barriers and model-only controls in [the ordinary suite](../scripts/check.sh).
The overflow variant is constructed only in [the model](../Theseus/Logic/Witnesses.lean).

## Matched body work

All nine bundles include the original quantified domain. The matching
requirements include each theorem in `theorems` and source evidence in
`adapters`. The links and execution evidence remain separate gates.

| Family | Required work | Important scope boundary |
| --- | --- | --- |
| Reference | `reference_bump` and `bump_spec` | Live arbitrary referent below INT_MAX. The launch fixture uses the earlier normalized translation. |
| Guard | `Guard.constructor_spec`, `destructor_spec`, `attempt_verified` | The first two lift machine proofs. The third uses real constructor, destructor and increment proofs. Quantification uses the supported caller layout, both exits and one restoration event. |
| Reverse | `implementation` with `matches_program` and `source_valid` | Any valid non-null subrange including empty, frame outside and room for private loop storage. |
| Queue | `implementation` and `certified` | Full public API including both failure branches, independent output and returned borrow. Retain the operational segment evidence for concurrency. |
| Unique | `implementation` | Full public API including move, self-assignment, readoption, replacement and destruction. |
| IntList | `implementation` | Construction, all action transitions and destruction. Compare identity, fresh allocation, reversal and retirement separately. |
| Mini | `Grow.implementation` | Copy growth with table refusal, partial rollback or commit. Preserve budget charges, old borrows where promised, invalidation and event order. The remaining vector API is a preservation gate. |
| Search | `generic` and `implementation` | Both modes of one first-match contract, including iterator operations, and the selected instantiations. |
| Cell | `implementation` and `method` | Saturation on a canonical int and resource transfer for a protected worker call. Preserve the separate entry, concurrent adequacy, overlap and cleanup proofs. |

## Matched caller work

| Family | Open proof roots | Linked normal outcomes |
| --- | --- | --- |
| Reference | `reference_client` | 82 |
| Guard | `restore_client` | 79 and 83 on distinct choices |
| Queue | `ClientA.caller`, `ClientB.caller` | 0, 20 |
| Unique | `Client.callerA`, `Client.callerB` | 42, 20 |
| Mini | `Caller.verify`, `History.verify` | 42, 19 |
| Search | `Caller.verify` applied twice | 1, 2 |
| Ring | `Client.callerWindow`, `Client.callerWeighted` | 20, 50 |

These are twelve caller inputs. The Search pair is a shared client pattern
with a different specialization and input. The weighted Ring client has
algorithmic loops. Keep its class visible when reporting routine automation.
No prior generator or handwritten method schedule earns strict automatic
credit. See the [library source index](LibraryVerification.md) for all
links, including the dynamic and reference-array examples. The concurrent
FIFO admits both 0 and 1. Its outcome equivalence concerns finite scheduled
paths under the modeled synchronization assumptions.

## Attributing work

[Ranges.lean](../verification/Ranges.lean) walks both type and value
dependencies from the imported declarations, including opaque terms and
private helpers, and follows inductive constructors. [The inventory script](../verification/inventory.py)
takes the closure per matched task, including caller-specific entries and
side conditions. It retains inclusive source line ranges for declarations
with source positions. The meter unions overlapping ranges. Generated
projections can have the same source line as their structure. The enclosing
declaration determines its category. Compiler-generated auxiliary terms
without their own range receive no additional handwritten charge.

The categories are reproducible attribution conventions. They do not measure
human time.

* Each theorem, including its statement, belongs to one category. The
  application proof category includes auxiliary machine lemmas. Source
  reconstruction, per-input side tables and adapter declarations are
  mechanical work too. The standalone specification, model, invariant,
  representation and mathematical lemma categories follow the fixed
  module and declaration rules in `role`. A theorem that mixes mathematical
  and mechanical steps is charged in full to its category.
* Shared support includes the generic proof modules reached by these tasks,
  the elaboration macros and reusable array, storage, control-flow and
  lifetime rules even when housed under a family. The `Contracts` and
  `Specs` files split out the application-specific increment predicates.
  The shared total includes the whole selected support modules apart from
  these mixed files. The underlying C++ machine, external packages and
  preservation-only proofs are outside the matched proof-work count.
* Declaration ranges omit standalone imports, namespace headers, section
  variables and comments outside a declaration. The generated category
  covers imported definitions reached by the selected roots. An entry
  discharged at the final link by reflexivity may leave no separate caller
  declaration. Final linking, witnesses and generated campaign code are
  outside the matched body and open-caller counts. Apply the same boundaries
  on both arms and disclose any new application-specific code in side files
  or generators. Kernel dependency inspection alone cannot detect such code.

## Reproduce the snapshot

Run from the built launch export. Set `inventory` to the absolute path of
the public `verification/inventory.py` in the checkout containing this guide.
The script reads the launch sources and their compiled modules from the
working directory, and the selection and snapshot from its own directory.

```sh
LEAN_NUM_THREADS=1 python3 "$inventory" --check
```

The check regenerates all rows, including 911 source and proof file hashes,
and compares bytes. It also checks that the 28 printed outcome equivalences
have the listed normal values. Use the separate [reproduction checks](LibraryReproduction.md)
for the actual kernel audit, regeneration from source and read-only import.
The snapshot is a measurement input. It supplies no premises to Lean proofs.
