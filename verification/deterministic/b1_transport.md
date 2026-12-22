# Four ways to use a shifted provider

[The projection controller](b1_transport.py) gives each public comparison
its own proof and audit. The first four use A's advance at position 6
in BA. The next four use B's destructor at position 15 in AB. Both
original positions were 1. The [common theorem](pair/transport.md)
uses a checked embedding to lift a source proof. After destruction, the
AB continuation reads the live accumulator outside B's image.

| Method | What establishes the local target |
|---|---|
| Prefix rebuild | Reprove in the combined header, then extend that prefix to main |
| Manual | Instantiate a generalized implementation with target evidence |
| Stable name | Check lookup and normalization before using the generalized implementation |
| Transport | Apply the source proof through the checked action on the judgment |

The operation and link are verbatim selections from
[ShiftRoutes](../../tests/framework/shift/ShiftRoutes.lean). Both targets
use the original public client, result 7, charge 19 and exact destructor
order. The separate [result proof](../../tests/framework/shift/ShiftResults.lean)
uses the execution witness. The witness gives existence for allocation
and release. The positive dependency graph stops before this witness
and the controls. All four environments import transport support.
The [term checks](../../tests/framework/shift/ShiftAudit.lean) distinguish
which mechanism actually proves the selected operation.

The downstream proof rejects a wrong target index and checks that a
generalized implementation alone fails the transport dependency check.
For B it removes the caller's external ownership. The isolated B request
still checks and the simultaneous batch fails. Stable-name controls use
modified Lean definitions. The omitted choice test is a local rule
example. Each audit checks the expected duplicate occurrences of
`Shift.action.eq_1` and `Action.mk.congr_simp` in `Stable` and
`Theseus.Framework.TransportBody`.

## Focused development checks

All 32 projected modules compiled with Lean 4.37.1, one thread and
synchronous elaboration under a 235 s per-command limit and
12,500,000 KiB address-space bound. The eight named checks acknowledged
all four modules in each directory. The reader matched 68 axiom
reports and 16 duplicate occurrence messages. Elaboration took 70.64 s
and named checks 30.02 s in total with prepared dependencies.

Each row below counts lexical tokens. The application column contains
the selected operation and link. Earlier proofs are the active local
Lean prerequisites before that application. The next column includes
the application, those proofs, 352,087 tokens of prebuilt Lean source,
930 of C++ and 196,230 of native translations. The last column includes
the downstream proofs, controls, archived comparisons and tooling.

| Target | Method | Application | Earlier proofs | Through application | Full file scope |
|---|---|---:|---:|---:|---:|
| A | Prefix rebuild | 73 | 91,397 | 640,717 | 805,005 |
| A | Manual | 59 | 92,939 | 642,245 | 804,972 |
| A | Stable name | 66 | 95,523 | 644,836 | 805,065 |
| A | Transport | 57 | 89,329 | 638,633 | 805,020 |
| B | Prefix rebuild | 104 | 93,077 | 642,428 | 805,135 |
| B | Manual | 59 | 95,154 | 644,460 | 805,063 |
| B | Stable name | 66 | 97,738 | 647,051 | 805,156 |
| B | Transport | 57 | 89,329 | 638,633 | 805,111 |

The [paired source split](pair/routes.md) measures both operations
together. The reader reconstructs its 41 files and 75,379 tokens.
Each method shares 26,940. Its additions in table order are 4,417,
5,242, 7,682 and 7,147. These spans overlap the whole-file comparison.
Transport has the smallest direct application in these examples.
Prefix rebuilding has the smallest paired addition. The focused
timings do not establish a speedup.

## Inspect and reproduce

From the project root the following prints the projected texts and
the support order for one slot. Select any of the eight slots by index.

~~~sh
python3 -IB -W error verification/deterministic/test_b1_transport.py -v
python3 -IB - <<'PY'
from pathlib import Path
import sys
sys.path.insert(0, "verification/deterministic")
import b1_transport as a
slot = list(a.base_slots(a.cov.policies()[1]).values())[0]
texts, case = a.design(Path.cwd(), slot)
print(case["order"])
for name, text in texts.items():
    print(name, text)
PY
~~~

Use the [route dependencies](pair/routes.md) and the public
[transport tests](../../tests/framework/Transport.lean) on the Lean
search path. Write the four returned texts as flat Lean modules in a
separate external directory for that slot. Put that directory first on
`LEAN_PATH` and use it as the working directory.

~~~sh
export LEAN_NUM_THREADS=1
set -- ShiftRoutes ShiftResults ShiftReject ShiftAudit
for m do
  lean -j1 -DElab.async=false -R . -o "$m.olean" "$m.lean" || exit 1
done
leanchecker -v "$@"
~~~

The [resolver](b1_resolver.md) also binds eight serial recipes in order.
Each supervised recipe describes 263 local modules, 195 prebuilt
and 68 to compile including 13 native translations. The 98 commands
include support checks, write and read of each translation, imports,
closure and named replay. The authenticated supervisor supplies events
to `produce`. The independent `check` reconstructs the operation, reports,
input files, receipts and resource totals. The source and projection
checks above supply no supervised measurement or promotion credit.
