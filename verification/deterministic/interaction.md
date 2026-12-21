# Loop inference and lifetime composition

The [loop-cleanup row](matrix/plan.json) crosses two traversal proofs with
two ways to close the same lifetime obligation. All eight combinations
worked on the public development inputs. Only the growth cleanup adapter
became smaller. The inference and composition inputs still require domain
proofs. Keep both choices explicit.

## MiniVector growth

[InteractionLoop](../../tests/framework/lifetime/InteractionLoop.lean)
fixes the linked copy judgment through the final test or the first
exception. The direct proof calls `Rebuild.copy_prefix`. The alternative
recurses over the unprocessed items and folds `SeparateLoop.budget`
over the proved transitions. After 13 entry slots each successful copy
uses seven. Exhaustion adds zero. Failure of a copy attempt adds three
for allocation refusal or eight for copy refusal, including the exception.
The step still supplies the frame, progress and concrete cursor change.
Growth changes the extent and permits a throwing body, outside the
fixed-extent returning fragment of [joint inference](joint.md).
The [additional debit theorem](../../tests/framework/lifetime/InteractionLoopCharges.lean)
checks the ticket exchange on either traversal given a batch of tickets
at the incoming cursor. It does not construct that input.

[Cleanup](../../tests/framework/lifetime/InteractionCleanup.lean) either
opens the destructor and derives retirement directly or composes the
active cut and decreasing prefix proof from [symbolic growth](growth.md).
The [fill proof](../../tests/framework/lifetime/InteractionCleanupFill.lean)
uses this choice on both original-item and appended-item failure.
[All four operations](../../tests/framework/lifetime/InteractionCleanupRun.lean)
share initial table refusal and successful publication. Publication still
uses the established destruction proof. With a funded table and too
little credit to finish, `reject` proves the exact rollback bill
`16 + 9 * prefix.size + d`, with `d = 2` for 71 or `d = 7` for 72.
Removing a release shortens the required word. A destructor price below
`2 * prefix.size + 2` contradicts the final memory size.

The [client adapter](../../tests/framework/lifetime/InteractionClient.lean)
abstracts the two proof inputs in five existing wrapper terms. It registers
each abstracted term as a checked theorem, then takes the chosen operation
and retirement at installation. The [links](../../tests/framework/lifetime/InteractionLink.lean)
all prove `Logic.VerifiedMain` with result 42 and no termination outcome.
The [audit](../../tests/framework/lifetime/InteractionAudit.lean) checks
the chosen dependencies, excludes alternate inputs and the old completed
provider, and adds the separate execution witness for each answer. It
also checks the two physical proofs of `Grow.events.eq_1`.

## IntList partial drain

[Interaction](../../tests/framework/partial/Interaction.lean) uses
`Manual.run` with handwritten cost and ownership or `Laws.atTest`
with joint inference. Both supply a paid false guard. Node deletion
happens inside the loop. The second choice concerns the normal return
of the method activation. [InteractionCleanup](../../tests/framework/partial/InteractionCleanup.lean)
derives leave and restoration directly or binds an indexed cut at the live
receiver. The latter consumes the block and pointer tickets, frames the
surviving list and preserves the caller actions and borrowed key.

The [audit](../../tests/framework/partial/InteractionAudit.lean) compares
the types and proof dependencies of four open operation roots and their
twelve paired caller results. Partial, complete and empty inputs spend six,
eight and two slots. An unrelated generation-two integer survives. The
controls exclude dropping the caller destructor, retaining a live receiver
despite paying six, losing the pointer ticket and paying only five.
These claims start at the specified call state.

## Costs and inspection

From the repository root, `python3 -IB verification/deterministic/interaction_costs.py`
checks the [pinned sources](interaction_costs.sha256) and returns the
line and token inventory in JSON. The sections below are source costs
using the project meter. Each total includes the common part once.

| Task | Common | Direct | Inferred loop | Composed cleanup | Both |
|---|---:|---:|---:|---:|---:|
| Growth | 7,680 | 8,103 | 9,544 | 7,879 | 9,320 |
| Partial | 1,335 | 2,300 | 2,317 | 3,410 | 3,427 |

Growth charges the whole 2,123-token wrapper template within common.
The direct and inferred loop adapters cost 32 and 1,473, the cleanup
adapters 265 and 41, and each assembly 126. Partial charges 29 and 46
for traversal, 828 and 1,938 for closing, and 108 per assembly. Both
tables are additive by construction. The 32-token wrapper benefits
from the existing traversal proof. The inventory gives whole imported
files separately since arms can share definitions from the same file.
The [segment lemmas](../../Theseus/Logic/SegmentCut.lean) add 404 tokens
in `engine.cuts` outside the arm totals. The extra debit and its audit
cost 3,262 outside the matched operations. Sharing the [two refusal
paths](panel/reduction.md) lowers the imported scan and settlement
total by 311 tokens. The matched arm ranges stay fixed.
These totals exclude controls and audit commands and cannot establish
overall effort or performance savings.

For compilation order and module roots inspect `details 4 growth-traversal`,
`details 4 growth-combinations` and `details 4 partial-combinations` with
the [phase selector](development/phases.md). Focused development checks
acknowledged nine growth modules in 8.43 seconds and three partial modules
in 2.51 seconds. The 55 and 27 named assumption reports respectively used
only the permitted axioms. These times cover each group together. They
give no per-arm speed comparison.
