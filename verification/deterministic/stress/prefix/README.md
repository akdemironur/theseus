# Completed members before a parent constructor throws

The [Phase 6 assignment](../../matrix/plan.json) varies a single prefix
length. [fixtures.py](fixtures.py) produces ten recipes, one eager and one
planned for each of 1, 2, 4, 8 and 16 members. Two early examples below cover
the planned two-member case and eager one-member case. The [extended
comparisons](../scaling.md) reach eight on both arms. [Waiting lists
and cuts](grouped.md) investigate the upper limit at 16.

The [public example](../../../../examples/library/body_failure.cpp)
supplies the caller, the child template and the failure pattern. Each
generated header specializes the number of fields and makes the child
constructors and destructors explicitly `noexcept`. All children borrow
one live integer. Each writes a distinct value when its destructor runs.
The parent throws 7 after publishing its last child. Its own destructor
would overwrite the integer with 0. It must never run. The outermost
child writes 31 last, so the catch returns 24. All sizes use this same
caller and expected result.

## What gets checked

For each size both arms receive identical C++ input, type, inventory,
link, independent witness and wrong-result input. The generator checks
that the field and initializer lists agree before proposing a plan. The
two-member lazy proof is

~~~lean
def expected : Failure.Expect := ⟨["Inner", "Outer"],["NestedPair"],31,24⟩

theorem caller : Certified program expected 7 [] := by
  prefix_plan ["Outer", "Inner"] [4, 3] ["_ZN5InnerD1Ev", "_ZN5OuterD1Ev"]
~~~

The eager arm runs [compose_recovery](../../../../tests/framework/lifetime/CompositionMode.lean).
The planned arm uses [PrefixPlan.lean](PrefixPlan.lean). It stops before
each publication and checks the next class against the field. At the
abort it reconstructs each `Sweep.cons` using a fresh generation-zero
receiver, its actual block and destructor key. The waiting suffix must
survive the call. Ended members remain allocated until retirement of
the owner. The last step checks the exception payload, the generation
and value of the borrowed integer, reclaimed storage, the protected
outside frame and the catch return.

Only publication and retirement selection are planned. Intermediate
construction, the destructor bodies and catch still use the existing
eager rules. The recipe assumes direct fresh member blocks starting at
three. A changed layout requires a new recipe. The term language admits
literal names and block numbers. A failed replay restores the proof state.
The lazy controls reject an empty plan, a wrong first class and an
incomplete ticket, then discharge the restored original goal.

[Link.lean](Link.lean) proves `Header.Linked` for the header and the
translated program. The program is closed. The caller proof does not
abstract over arbitrary header replacements. The header record equality
transfers the destructor inventory to the header in `linked`. This result
also gives `VerifiedMain`. The adequacy projection `safe` covers every
finite prefix. `unique` follows the uniform segment to the handler and
its return, proving equality of words and outcomes across final walks.

The witness checks the exact ordered transitions by kernel reduction of
`RollbackTrace.record` with the [existing stress budget](../../../../scripts/framework_stress.py)
of 8,000 steps, independent of size. The original standalone body-failure
fixture and its fuel remain unchanged. No C++ runs natively. The witness
does not import the program proof or the header. A separate
[audit](Audit.lean) combines the witness and segment. For two members
it proves that a terminal walk exists exactly at result 24 with the
adoptions of blocks 3, 4 followed by entries into blocks 4, 3, including
the exact generations and destructor declarations.

Both samples passed eleven named axiom checks under `Stress` and the
transitive dependency tests. The roots are `caller`, `header`, `linked`,
`safe`, `unique`, `witness`, `exactTrace`, `reachable`, `exactResult`,
`wrong` and `wrongOrder`. The audit rules out a reordered retirement
at the right answer, or an omitted retirement at size one. The wrong
link expects 25 and must fail specifically at the `linked.left` type
mismatch. The independent witness also refutes that judgment. Dropping
the last observed root fails the inventory check. [test.py](test.py)
exercises omission of each root, duplication, stale field and initializer
orders and unrelated failure messages.

## Reproduce the development checks

Start at the project root with built project libraries, including
`Theseus.Framework.LifetimeComposition`, the native importer, the pinned
elan toolchain, Clang 22 and GNU time. The following uses new external
outputs. Both arms use `CompositionMode` and `tests.framework.KernelDeps`.
The lazy job additionally takes `PrefixPlan`. Compile these sources in
the separate support directory or use compatible checked objects. The
sample runner copies only the named objects and checks recorded hashes.
The hashes establish file consistency and do not replace fresh proof checks.

~~~bash
set -eu
unset THESEUS_PROJECT LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS=1
src=verification/deterministic/stress/prefix
out=$(mktemp -d)
s="$out/support"
mkdir -p "$s/tests/framework"
python3 -I -B -W error "$src/test.py"
python3 -I -B -W error "$src/fixtures.py" > "$out/catalog.json"
sha256sum "$out/catalog.json"

lake env lean -j1 -R tests/framework/lifetime -o "$s/CompositionMode.olean" \
  tests/framework/lifetime/CompositionMode.lean
lake env lean -j1 -R . -o "$s/tests/framework/KernelDeps.olean" tests/framework/KernelDeps.lean
LEAN_PATH="$s" /usr/bin/time -v -o "$s/time" lake env lean -j1 -R "$src" \
  -o "$s/PrefixPlan.olean" "$src/PrefixPlan.lean"
sha256sum tests/framework/lifetime/CompositionMode.lean "$s/CompositionMode.olean" \
  | cut -d' ' -f1 > "$s/CompositionMode.inputs"
sha256sum tests/framework/KernelDeps.lean "$s/tests/framework/KernelDeps.olean" \
  | cut -d' ' -f1 > "$s/tests/framework/KernelDeps.inputs"
sha256sum "$src/PrefixPlan.lean" "$s/PrefixPlan.olean" \
  | cut -d' ' -f1 > "$s/PrefixPlan.inputs"

python3 -I -B -W error "$src/sample.py" "$out/catalog.json" "$out/prefix-02-lazy" prefix 2 lazy --support "$s"
python3 -I -B -W error "$src/sample.py" "$out/catalog.json" "$out/prefix-01-eager" prefix 1 eager --support "$s"
~~~

For the two observed jobs at `5fa03fd` the catalog SHA-256 was
`215c58717c09800c0980336eee1449c9157f695fd95a69632202cabea0b0122e`.
Use the [current catalog](../README.md#catalog-revisions) for new jobs.
The importer SHA-256 was
`c939bba8058024156c30efa4168ee8fc4d6085aea7fde68055cf5dbd4488b533`.
The initial support build failed to resolve `lifetime_eq`. Opening the
scoped `CoreLife.Validator` syntax fixed it. The corrected support module
took 0.77 seconds and produced 818,296 bytes. These jobs used existing
objects for the other two support modules.

## Bounded costs

The catalog uses the [public lexical counter](../../../../scripts/framework_measure.py).
The eager invocation takes four tokens. Each row includes both generated
C++ units. The proof invocation excludes the specification.

| Members | C++ tokens | Specification | Lazy nodes | Lazy invocation | Witness tokens |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 121 | 34 | 2 | 17 | 293 |
| 2 | 164 | 38 | 4 | 27 | 373 |
| 4 | 250 | 46 | 8 | 47 | 501 |
| 8 | 422 | 62 | 16 | 87 | 757 |
| 16 | 766 | 94 | 32 | 167 | 1,269 |

The planner takes 488 tokens, the generator 2,671, the runner 2,025,
static checks 756, link 453 and base audit 647. Lazy audit controls
add 62. The catalog also lists the selected existing proof laws and
harness modules. Those figures do not measure the full import closure.

| Development job | Proof seconds | Sampled HB | Proof peak KiB | Proof bytes | All stages seconds |
| --- | ---: | ---: | ---: | ---: | ---: |
| Lazy 2 | 4.223 | 46,952.459 | 1,476,184 | 269,608 | 13.08 |
| Eager 1 | 2.419 | 23,365.107 | 1,465,936 | 211,720 | 10.68 |

[sample.py](sample.py) records the environment, inputs, support hashes,
exact stage commands, exit codes, times, profiles and resident peaks in
`input.json`, `stages.json`, `summary.json` and stage files. Each native
translation has a separate read-only validation. The [stress convention](../../../../docs/Stress.md)
gives sampled heartbeat figures. Each Lean command uses one thread and
the public 25 million heartbeat ceiling. Each import or Lean stage has
a 240-second timeout. Totals include process startup and omit support
compilation. The development jobs differ in size and used a shared host.
They support no performance comparison. For the later named kernel checks see the [additional sizes](../scaling.md).
Fresh-output repeats, paired measurements, complete proof and import
accounting and separate planning costs remain open.
