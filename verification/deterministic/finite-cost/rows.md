# Which proof did each stack operation use?

The [caller](../../../tests/framework/finite-open/OpenClient.lean) consumes
provider rows **0, 8, 16, 12, 33, 26, 23, 22 and 1**. Row 12 refuses a
third push on word 5. Row 22 returns 2 on the third pop. Both leave
the word intact. The nine replies give 20,120,111, with the caller's
storage restored to zero after closing.

[ProviderRows](../../../tests/framework/finite-rows/ProviderRows.lean)
opens the existing proof of `BitStack.operations`. It follows the
constructor fields and list proofs to 36 applications of `Direct.prove`,
including all seven closes. It compares the actual program and header
link variables, definition lookup, key, words and reply. It follows
the continuation through taken (T) and skipped (F) branches, scopes (B),
skip updates (S), assignments (W) and return (R). An unsuccessful push
takes TBR. A successful one takes FSWR.

[ClientRows](../../../tests/framework/finite-rows/ClientRows.lean) uses
[LiveCalls](../../../tests/framework/finite-rows/LiveCalls.lean) to follow `BitStack.caller` from `Main.begin` through final return.
Each application must use the public table binder and agree with the
entry's call and operand locations, declaration and storage. The
[reader](rows.py) checks these streams against the pinned [list
model](stack.py), [native declarations and projection](open.md) and
call sites in [client.cpp](../../../tests/framework/finite/client.cpp).
It also checks the two messages from the installed certificate audit
and requires one replay acknowledgement per inspection module.

## Connecting the table to the installed client

[LinkedRows](../../../tests/framework/finite-rows/LinkedRows.lean) uses
[LiveInstall](../../../tests/framework/finite-rows/LiveInstall.lean) to follow
`BitStack.linked` through `Certified.project` and `Certified.link`.
It substitutes the actual arguments before inspecting `Certified.mk`.
Each public operation must project the installed table and forward the
action, abstract state and three implicit storage arguments intact.
The caller must use that public table and the selected entry dispatch.
The operation sequence must use the same provider. The normal-result
proof must use the very proof of main stored in the certificate.

Four altered proofs pass kernel type checking at the original types.
Two use a projection of the table from the certificate, one with the
original provider in a dead local. The other two substitute proofs in
the sequence and in the final safety argument. Each inspection must
fail at the intended receiver. The check compares live syntax since
proof irrelevance would make a type-only test insensitive to the change.

Before the hidden provider was added, the three inspections added 409 lines and 4,825 lexical tokens to the
[entry audit inventory](open.md). The client contributes 1,655, the
provider 1,642 and the installed certificate 1,528. With these checks
the source total through audit is 236,619 tokens across 133 files,
excluding translations and the Python readers. In a focused observation
using retained provider and caller objects the inspector compilations
took 0.88, 0.83 and 0.86 seconds. Named replay of these three took
5.26 seconds. The object graph contained 115 project modules.

## Reproduction

The [phase selector](../development/phases.md) includes the three
inspections in `finite-open`. It uses the native inputs and projection
from that trial. The final inspection checks all three logs again.
The normal driver checks the complete set of replay acknowledgements.

```sh
dev=verification/deterministic/development
python3 -IB "$dev/phases.py" details 12 finite-open
python3 -IB "$dev/phases.py" run 12 finite-open "$trial"
python3 -IB "$dev/phases.py" check 12 finite-open "$trial"
```

For just the inspections, choose an unused directory for `rows`.
Use Bash at the project root with `native`, `base`, `LEAN_PATH` and `out` from the
[open stack build](../../../tests/framework/finite-open/README.md). Build the
[representation-independent branch](../../../tests/framework/finite-hidden/README.md#reproduce)
in the same shell to obtain `hiddenRoots`. Keep both caller paths separate
from their providers until installation. The joint inspection checks each
of the 36 rows again on the second provider. Its success log retains the
original two lines. The [updated costs](hidden.md) cover both inspections.

```sh
set -eu
a=tests/framework/finite-rows
f=verification/deterministic/finite-cost
mkdir "$rows"
pub="$out/client:$out/public:$out/model"
lib="$out/provider:$out/header:$out/model"
LEAN_PATH="$out/model:$base" lean -j1 -DElab.async=false -R "$a" \
  -o "$rows/LiveCalls.olean" "$a/LiveCalls.lean"
LEAN_PATH="$rows:$pub:$base" lean -j1 -DElab.async=false -R "$a" \
  -o "$rows/ClientRows.olean" "$a/ClientRows.lean" > "$rows/client"
LEAN_PATH="$lib:$base" lean -j1 -DElab.async=false -R "$a" \
  -o "$rows/ProviderRows.olean" "$a/ProviderRows.lean" > "$rows/provider"
export LEAN_PATH="$rows:$LEAN_PATH"
lean -j1 -DElab.async=false -R "$a" -o "$rows/LiveInstall.olean" "$a/LiveInstall.lean"
export LEAN_PATH="$hiddenRoots:$LEAN_PATH"
lean -j1 -DElab.async=false -R "$a" -o "$rows/LinkedRows.olean" \
  "$a/LinkedRows.lean" > "$rows/linked"
leanchecker -v LiveCalls LiveInstall ProviderRows ClientRows LinkedRows > "$rows/replay"
python3 -IB -W error "$f/rows.py" "$native" "$out/public/OpenEntry.lean" \
  "$rows/provider" "$rows/client" "$rows/linked" "$rows/replay"
python3 -IB -W error "$f/test_rows.py" "$native" "$out/public/OpenEntry.lean"
```

The audits reject a full-stack key swap despite identical effects, a
wrong stored word, a changed pop reply and an exchanged guard path.
They also reject two proxies with the correct proposition, including
one containing the genuine body as an unused binding. The client rejects
a successful full push and a same-type table swap with a dead reference.
The [stream controls](test_rows.py) remove and duplicate every line and
alter the ordering, sites, values, projection and acknowledgements.

These are development audits specific to the current term shapes and
rule arities. Lean executes the inspections during elaboration. Replaying
their definitions checks their kernel terms. The independent reader
checks retained output, so it cannot attest that a command ran. Retain
the commands, exit codes and original streams separately. The same
inspection modules check the [public entry](../../../tests/framework/stack-entry/README.md)
and its separate outcome proof. These checks
add no proof steps to either input and give no unassisted score.
