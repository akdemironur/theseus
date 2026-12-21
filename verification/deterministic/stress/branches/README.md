# Nested guard plans

The [Phase 6 row](../../matrix/plan.json) assigns five depths and two
arms. [fixtures.py](fixtures.py) generates all ten recipes. Focused
development checks cover [both routes](../paired.md) at all five depths. Neither
pass of the paired study has run.

## Reproduce the two development checks

Start in the project root with the pinned Lean installation, built project
libraries, native importer and Clang 22 available. Use a new external
output directory for each job. On Linux with elan and GNU time, run

~~~bash
set -eu
unset THESEUS_PROJECT LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS=1
src=verification/deterministic/stress/branches
out=$(mktemp -d)
python3 -I -B -W error "$src/test.py"
python3 -I -B -W error "$src/fixtures.py" > "$out/catalog.json"
sha256sum "$out/catalog.json"

s="$out/support"
mkdir "$s"
sha256sum "$src/BranchPlan.lean" .lake/build/lib/lean/Theseus/Framework.olean > "$s/inputs"
/usr/bin/time -v -o "$s/time" lake env lean -j1 -R "$src" \
  -o "$s/BranchPlan.olean" "$src/BranchPlan.lean"
sha256sum "$s/BranchPlan.olean" > "$s/outputs"

python3 -I -B -W error "$src/sample.py" "$out/catalog.json" "$out/branches-02-lazy" branches 2 lazy --support "$s"
python3 -I -B -W error "$src/sample.py" "$out/catalog.json" "$out/branches-01-lazy" branches 1 lazy --support "$s"
~~~

The eager command takes the same arguments through the depth, followed by
`eager` with no support directory. The catalog SHA256 at `5eb30a8` was
`3cbc9a425e7f6c9a033aaab24d2d4cf431331aa630e46c71e52c0f9fb131b620`.
Use the [current catalog](../README.md#catalog-revisions) for new jobs.
The native importer SHA256 was
`c939bba8058024156c30efa4168ee8fc4d6085aea7fde68055cf5dbd4488b533`.
The local support object SHA256 was
`98ae36a49c9fa8b0c80e809b2585322ed5ffd0d9e283f6633434604d01ba4cbd`.
Compile support from the current source. The digest checks only establish
consistency with the supplied files.

## Replay and inspect

The [public generator](../../../../scripts/framework_stress.py) supplies
`reference("depth", n)`, the header, main, open caller and eager
`cpp_verify` proof. Both arms have the same provider type, link and
witness. For any signed input `x` satisfying `Fits x`, the final cell
and the return value must both equal `if x < 1 then x + 1 else x`.
The sole increment is reached only under every guard. Main passes zero.

Inspect `entries[].nodes` in the catalog. Each node has its header line,
a path of true and false decisions, and one instruction. For depth two
the provider uses

~~~lean
branch_plan link [outer 2, resume, scope, nested 1, scope, increment,
  answer, skipNested, answer, skipOuter, answer]
~~~

[BranchPlan.lean](BranchPlan.lean) first selects the definition through
the header link. Each comparison applies a source branch rule and checks
the literal in the actual imported expression. A nested block uses
`Fallthrough.resume` and explicit `Fallthrough.scope`. Both paths receive
their own local hypotheses. Each return proves the final store and result.
The increment must discharge its signed bound. The plan cannot supply
these facts. To work one instruction at a time, start with
`cpp_enter using link`, then `branch_step outer 2` on the depth-two
example. The resulting goals admit manual proofs. Whole-plan replay
restores the initial proof state on failure.

The first depth-two attempt failed at the nested guard because the plan
omitted the scope after resume. The corrected generator emits that scope,
with a regression in [test.py](test.py). The check also rejects a full
plan with a changed guard bound, a truncated plan, an unknown rule and a
return instruction on the guard. It then discharges the original goal
using the checked provider. The independent witness uses kernel reduction
with 8,000 steps. Neither C++ source runs natively.

## Recorded coverage and limits

[sample.py](sample.py) validates the catalog, writes one recipe, runs native
import and read-only validation for both units, then checks the provider,
open caller, link, normal-result adequacy, witness and dependency audit.
Both samples report exactly the eight Stress roots `provider`, `caller`,
`header`, `linked`, `safe`, `witness`, `exactResult`, `wrong`, using only
the three allowed axioms. The negative audit removes the observed provider
entry while keeping the expected list fixed. The incorrect open caller
leaves the goal `Int.ofNat 1 = Int.ofNat 2` at `case.cpp:5:10`. A separate
theorem uses the witness to refute a verified result of two.

| Depth | Header tokens | Lazy nodes | Lazy invocation tokens |
| ---: | ---: | ---: | ---: |
| 1 | 26 | 5 | 17 |
| 2 | 32 | 11 | 30 |
| 4 | 44 | 19 | 48 |
| 8 | 68 | 35 | 84 |
| 16 | 116 | 67 | 156 |

The specification has 60 lexical tokens and the eager invocation has six.
The support module adds 530 tokens, generator 2,180, runner 1,509 and
static controls 1,013. Support compiled in 0.76 seconds to 774,672 bytes.

| Lazy depth | Provider seconds | Sampled HB | Provider peak KiB | Proof bytes | All stages seconds |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 0.565 | 1,305.803 | 1,415,024 | 76,040 | 9.14 |
| 2 | 0.615 | 1,849.033 | 1,417,408 | 99,616 | 9.14 |

The single-job runner retains `input.json`, exact commands, exit codes,
elapsed time, peak RSS and digests in `stages.json`, per-stage logs,
profiles and `summary.json`. The [meter](../../../../scripts/framework_measure.py)
uses a 240-second timeout per stage, one thread and the existing provider
heartbeat budget. Sampled HB follows the [stress convention](../../../../docs/Stress.md).
Stage totals include process startup and exclude the support build.
Existing libraries and a shared host limit interpretation. These checks
give no performance or adoption verdict. Eager proofs, larger depths,
paired passes, independent kernel replay, complete import and expression
accounting, and separated planning and reconstruction costs remain open.
