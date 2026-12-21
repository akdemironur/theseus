# Queue stress fixtures

[The Phase 6 matrix](../../matrix/plan.json) assigns two dimensions, five
sizes, two arms and two passes. [fixtures.py](fixtures.py) generates all
20 input recipes before either pass. The two early examples below are now part of
[development comparisons](../scaling.md) on both axes through 16.
The paired study remains open.

## Reproduce the two focused examples

Use a checkout with its pinned Lean installation, built libraries and
native importer already available. Use an unused directory outside the
checkout. From the project root on Linux with elan, run

```bash
set -eu
unset THESEUS_PROJECT LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS=1
src="$PWD/verification/deterministic/stress/queue"
out=$(mktemp -d)
python3 -I -B -W error "$src/test.py"
python3 -I -B -W error "$src/fixtures.py" > "$out/catalog.json"
sha256sum "$out/catalog.json"

s="$out/support"
mkdir "$s"
export ELAN_TOOLCHAIN=$(cat lean-toolchain)
export LEAN_PATH="$PWD/.lake/build/lib/lean:$PWD/.lake/packages/iris/Iris/.lake/build/lib/lean:$PWD/.lake/packages/Qq/.lake/build/lib/lean:$PWD/.lake/packages/batteries/.lake/build/lib/lean"
sha256sum "$src/QueuePlan.lean" > "$s/inputs"
timeout 240 "$HOME/.elan/toolchains/leanprover--lean4---v4.37.1/bin/lean" \
  -j1 -DmaxHeartbeats=25000000 -R "$src" -o "$s/QueuePlan.olean" "$src/QueuePlan.lean"
python3 -I -B -W error "$src/sample.py" "$out/catalog.json" "$out/calls-02-lazy" calls 2 lazy --support "$s"
python3 -I -B -W error "$src/sample.py" "$out/catalog.json" "$out/live-02-lazy" live 2 lazy --support "$s"
```

The measured catalog SHA256 at `5eb30a8` was
`8d50334172536558e1729afe285f78ef643ef141e63e5aeee6ff1c30ab4d85d8`.
Use the [current catalog](../README.md#catalog-revisions) for new jobs.
The importer SHA256 was
`c939bba8058024156c30efa4168ee8fc4d6085aea7fde68055cf5dbd4488b533`.
The local QueuePlan object SHA256 was
`4f0a6c3ce5439a603e466e4a127d8df39ed430139ec7f26a154040f115c669c5`.
Build this support object from source in the same checkout. Its source
digest check cannot establish the provenance of an arbitrary binary.

## What varies

The public [borrowed generator](../../../../scripts/framework_stress.py)
supplies the unmodified [queue header](../../../../examples/library/queue.hpp),
the C++ main, the eager `cpp_client` command and the common link and
witness sources. Each main constructs one queue over 16 zeroed cells.
On the calls axis N pushes of 7 must succeed. Each has a guard returning
1 on failure. The live axis adds N scalar locals and attempts a single pop
from an empty queue. It must preserve the oldest local, 23. Both families
must clean up and return 23. Depth stays one. Calls also vary the number
of guards and the length of the stored sequence.

The lazy arm proposes names from the C++ statements before importing the
program or running Lean. Each catalog node gives its source line and rule.
[QueuePlan](QueuePlan.lean) consumes one node per `Borrowed.Plan` goal,
applying the corresponding array, construction, scalar, guarded effect or
return theorem. For example, the first smoke input uses

```lean
theorem caller {V : View} (spec : Spec program V) :
    VerifiedMain program (· = 23) (fun _ => False) := by
  queue_plan spec [buffer, construct, push, push, answer]
```

Entry, receiver and output lookup, scope, separation, space, return
value and cleanup obligations still have to close against the actual
translation. State reduction follows the private helpers in
[BorrowedMode](../../../../Theseus/Framework/BorrowedMode.lean) and uses
`change` for definitional equality. Side conditions and cleanup still
use ordinary eager rules. The plan specializes statement and effect
selection only. It contains no proof terms, executable callbacks or
claim about an imported declaration. The same schedule can be valid for
more than one program. Input identity comes from the catalog and native
import checks.

## Checks

[sample.py](sample.py) accepts a single axis, size and arm in an unused
directory. The eager arm omits `--support`. It regenerates and checks the
catalog, writes the selected inputs, then imports the header and client
with `--library` and `--link` respectively. Each native write is followed
by read-only validation of the same translation and source digests. The
witness uses 8,000 steps and kernel reduction. No native C++ is run.

The open caller imports the public contract. A separate link supplies
`Applications.Bounded.implementation` through the checked header relation.
The generated audit checks public-rule dependencies, implementation and
witness barriers, the certified provider, normal-result adequacy, exact
outcome and refutation. Both smoke inputs yielded exactly the seven
expected Stress roots `caller`, `header`, `linked`, `safe`, `witness`,
`exactResult`, `wrong`, with only the three permitted axioms. Removing
the last observed root fails the inventory check. The [static tests](test.py)
also omit each root individually and duplicate one.

The open proof requesting 24 fails specifically at the return equality.
Independently, the witness contradicts any such verified result. A
truncated, incorrectly ordered or unknown plan is rejected on the
original goal, subsequently discharged using the checked caller.
A timeout or unrelated error receives no negative credit.

## Development costs and limits

| N | Calls C++ tokens | Live C++ tokens | Calls plan nodes | Live plan nodes | Calls invocation tokens | Live invocation tokens |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 50 | 54 | 4 | 5 | 14 | 16 |
| 2 | 63 | 59 | 5 | 6 | 16 | 18 |
| 4 | 89 | 69 | 7 | 8 | 20 | 22 |
| 8 | 141 | 89 | 11 | 12 | 28 | 30 |
| 16 | 245 | 129 | 19 | 20 | 44 | 46 |

The specification has 29 tokens in both arms. The eager invocation has
four. The planned invocation includes the generated instructions. The
catalog records per-file costs and digests including harness inputs and
selected borrowed rules. QueuePlan contributes 645 lexical tokens,
the fixture generator 2,002, the runner 2,025 and the controls 589.
Compiling support took 0.73 seconds and produced 869,304 bytes.

| Lazy sample | Main translation tokens | Proof seconds | Sampled HB | Proof peak KiB | Proof object bytes | All stages seconds |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| calls 2 | 6,844 | 0.615 | 1,956.099 | 1,421,556 | 56,240 | 9.30 |
| live 2 | 6,705 | 0.666 | 2,859.259 | 1,425,752 | 67,728 | 9.21 |

The [meter](../../../../scripts/framework_measure.py) records individual
stage commands, logs, RSS, time, bytes and profiles under each sample.
Heartbeat samples use the [stress convention](../../../../docs/Stress.md).
All stages use one worker, a 240-second limit and the original Lean
command budget. Whole-case time includes startup and excludes the common
support build. These observations use existing dependencies on a shared
host. They give no speed, effort-reduction or transfer verdict. The [later named checks](../paired.md) and [additional inputs](../scaling.md)
measure both proof routes. The paired fresh and repeat trials, full closure
accounting, separate search and reconstruction costs and cold builds remain open.
