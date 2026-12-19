# Calling a MiniVector through two contracts

A script can grow the vector, try a reserve past the implementation limit,
catch the exception, clear it and keep using it. A saved address may cease
to designate a live object. The caller retains the pointer variable through
cleanup and never reads the retired target.

## Open proof

The client imports the native translation and the interface. Both premises
describe the same vector and growth plan. The source view is abstract.

```lean
import Theseus.Applications.Series.Interface
import Theseus.Library.Mini.HistoryProgram

open Theseus Library.Mini Logic
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

example {c : Caller.Views} {s : Append.SourceView}
    (localOps : Caller.Spec historyProgram c)
    (methods : History.Spec historyProgram c.v c.pv s) :
    VerifiedMain historyProgram (· = 19) (fun _ => False) := by cpp_client
```

`Framework.Companion.Interface` registers an extractor, an exact entry
judgment, an admissibility test, an observation and a proof from the two
contracts. The resolver checks the program and both shared views. A missing
or ambiguous companion leaves a tagged goal at the observation. An incorrect
requested value leaves the answer equality. With an abstract result the
caller can resume from a lemma about the result. See
`tests/framework/HistoryClient.lean`.

The automatic grammar covers a plan, a vector, two tracked locals with
literal inputs, two pushes and a saved first address. Each subsequent
operation is a discarded call inside a block with one empty, named integer
handler. Supported calls are `size`, `capacity`, `clear`, `reserve` and
`reserve_move`, with nonnegative literal requests. The last observation is
capacity. An optional preceding size test returns a literal on the nonempty
path. The extractor needs at least two named handlers to instantiate the
shared local setup. The generic theorem `Series.verify` retains the original
`History.verify` type for every admissible finite script, including shorter
ones. Both preserve the original `Caller.Valid` conditions. The setup also
uses fields for a different client. Their fixed witnesses in `scenario` add
no calls to the program.

Names, locations and values come from the imported expressions.
`Framework.Sites.collect` matches formal keys against the source and rejects
a key assigned two different locations. It only proposes locations.
`Series.entry` still checks the entire initial configuration, including
receivers, arguments, handler parameters and return expressions. Charge
the shared Mini syntax, extractor, registration and proofs as application
work alongside both new clients.

## Why a caught refusal is safe

`Series.runLines` derives a trace by induction from the single operation
law `History.call`. `Framework.attempted` establishes the lexical block
and handler under the actual transition relation. `History.normal` and
`History.rollback` supply the respective continuations. Each carries the
current permissions, plan state, frame and accumulated events. With the
default unrestricted plan, accepted reserves take the larger capacity,
excessive requests preserve it and only a clear changes size. The proof
derives these facts from the abstract transition constructors.

The proof reuses `Caller.enterScript`, `fill`, `Saved.captureFirst`,
the frame and observation laws, `Caller.close` and `Complete.verified`.
For `n` operations the conservative room requirement is
`95 + n * (9 * (2 + n) + 27) + 2 * n` with one extra slot for a size
test. This includes retired storage and caught attempts. Both returns
release the source objects, saved pointer variable, vector and plan.

`Series.Public` proves the original result 19 and the independent
`tests/framework/history_guard.cpp` result 41. The latter returns early
after moving elements and catching an excessive request. `SeriesLink`
discharges both contracts and header obligations separately and derives
finite-prefix safety. `SeriesWitness` obtains executions independently.
`SeriesResults` combines them with safety to characterize the possible
outcomes and refute two wrong answers. These witnesses establish no
termination guarantee for every execution.

## Opt-in replay

Build the CLI and application modules, then run the generated proof cells.

```sh
lake build theseus Theseus.Applications.SeriesResults Theseus.Library.Dynamic.InventoryWitness
EPHYRA_TESTS=1 EPHYRA_REPLAY=470321:0 EPHYRA_SEED=470331 \
  CXX=g++ CLANGXX=clang++-22 python3 -B fuzz/history_clients.py --controls --boundaries
```

Each draw produces a direct and a guarded caller with changed identifiers
and layout. `Caller.lean` receives only the two abstract contracts, requested
answer and common invocation. Separate checks audit dependencies, link
against the implementation and compare capacity, remaining size and room
with the independently computed model. Native comparison follows the
checked link. The script compares all acquisition and release events,
fixed execution, complete coalesced exploration and four GCC/Clang builds
at O0 and O2. The generated requests fit a signed integer, the usable
tables have at most 31 slots, the unrestricted plan outlives all users,
and only a live first element is borrowed. Native comparisons assume the
small allocations succeed. Incomplete exploration is recorded as a failure.
Controls reject a stale input, edited declaration ID, stale header, incorrect
answer, absent companion and duplicate companions.

## Chaining operations after two failed reserves

The [other caller](../examples/library/vector.cpp) limits copies and
allocations. Each failure occurs after a legal prefix of successful work.
Its handler checks the code and destruction counter. The saved pointer
is still valid when the handler checks the address of the first object.
The subsequent append borrows an existing element. After relocation the
client keeps the old pointer bits without using them to access the old
element. The proof releases the vector, saved pointer and locals before
returning 42.

The [open proof](../Theseus/Applications/Reusing.lean) is assisted.
`cpp_compose [rules] using (side)` applies a matching rule only when its
side premises close and exactly one continuation named `next` remains.
It preserves that continuation for the next source operation. The range
client uses the same mechanism for local declarations. The rollback
adapter still pays for the entry schema, individual operation rules,
setup, budget facts, termination of the non-growing reserve suffix and
the handwritten composition steps. The [entry reader](../Theseus/Applications/ReusingInput.lean)
recovers the parameters from the imported program. Equality with the
entire selected entry remains a separate proof obligation. Both links
use the original public vector implementation. The separate growth body
comparison in [Growth](Growth.md) measures that operation on its own.

Build the outcome checker and inventory model before generated trials.
Use the same independent allocation model for both caller families.
Every completed draw checks the outcome witness and allocation schedule
in a separate Lean module after the open proof, link and native runs.

```sh
lake build Theseus.Applications.ReusingResult Theseus.Library.Dynamic.InventoryWitness
EPHYRA_TESTS=1 EPHYRA_REPLAY=470347:0 EPHYRA_SEED=470353 \
  CXX=g++ CLANGXX=clang++-22 python3 -B fuzz/history_clients.py --rollback --controls --boundaries
```

The rollback option checks one assisted proof per input. It checks the
counter values and room, and rejects an incorrect answer. The two entry
budgets and changed source premise have independent negative tests in
[Reusing](../tests/framework/Reusing.lean).
