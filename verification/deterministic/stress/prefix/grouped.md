# Reducing repeated checks in rollback

[The paired series](../scaling.md) retains the failure at size 16.
This follow-up compares two changes after observing that failure.
The parent constructor throws after all children are initialized. The
proof must follow actual destructor bodies in reverse order, skip the
parent destructor, reclaim the expected places, preserve the outside
frame and take the intended handler. Every completed route must prove
`Certified program expected 7 []`, link to 24 and reject both 25 and
the altered destructor order.

## Two changes

1. [Group the waiting slots](GroupedPrefix.lean). `preserve` turns
   equality of two maps over the same ticket list into the required
   equation at every remaining block. It needs neither a sorted layout
   nor distinct addresses. `changed` rules out a mismatched slot.
   Waiting for 16 members takes 15 nonempty suffix comparisons in place
   of 120 separate equations. All 120 lookups remain. There is still
   one finished-block obligation for each destructor.
2. [Group the leaf and name stores](SplitPrefix.lean). The
   `PackedLeaf.packed` theorem projects all nine checks, including
   the launch on **arbitrary** continuations and stacks, from equality
   of two records. It calls `Leaf.explicit` with the original `Exec`
   body proof. Definition lookup, nonzero address, non-main status,
   presence and `cpp_member_body` stay separate. After publication and
   each destructor, use a checked definition of the current memory and
   leave the continuation as a new goal. Resolve these goals inside out.
   `closeCuts` refuses outstanding variables, incomplete proofs and any
   change in the original proposition under kernel conversion. The
   local definitions are available to the checker. No code generated
   for them is run. The grouped waiting rule remains in use.

The second experiment changes both destructor proofs and representation
of intermediate states. It does not isolate those two effects.
Neither modifies the imported program, fuel, proof options, destructor
tickets or stage limits. Both remain opt-in development experiments.

## The four-member comparison

Both changes pass all 11 audit roots. Matching each route to the earlier
planned proof also compares the definition of `Stress.expected`.
The planner and both alternatives take the same three lists as input.
The eager invocation has four tokens, and the planned invocations have
47 each. Timings are single observations.

| Method | Proof seconds | Sampled proof heartbeats | Proof peak KiB | Named replay seconds | Modules | Resolved imports |
|---|---:|---:|---:|---:|---:|---:|
| Eager | 11.672 | 135353.425 | 1489064 | 5.372 | 3 | 2835 |
| Plan | 11.688 | 134069.022 | 1489548 | 7.380 | 7 | 2836 |
| Waiting groups | 11.337 | 129908.471 | 1487932 | 7.781 | 8 | 2837 |
| Groups and cuts | 10.386 | 120924.019 | 1484584 | 8.057 | 9 | 2838 |

The named replays differ in scope. The eager route uses the first
sample's inputs and witness. The other two include their new tactic
modules. At four the new support modules took 0.716 seconds for the
grouped arm, and 0.715 plus 1.016 for the arm using cuts. Peak KiB
during the two new replays was 1163916 and 1163544.

Extracting a lemma can make the outer proof artificially small. For
example, the final caller alone has depth 237. [Count every body](../bodies.py)
in `Proof.olean` including the auxiliary declarations. Each type and
value has a separate binder-aware count. The sums can count identical
expressions in different declarations many times. Depth is the maximum
across all values. The support column totals serialized `PrefixPlan`,
`GroupedPrefix` and `SplitPrefix` objects where used. It excludes the
shared `CompositionMode` and core framework.

| Method | Declarations | Theorems | Type sum | Value sum | Depth | Proof bytes | Extra support bytes |
|---|---:|---:|---:|---:|---:|---:|---:|
| Eager | 204 | 203 | 383366 | 160489 | 504 | 380376 | 0 |
| Plan | 205 | 204 | 383492 | 151690 | 504 | 384168 | 818296 |
| Waiting groups | 202 | 201 | 375436 | 143363 | 504 | 378288 | 1609896 |
| Groups and cuts | 196 | 186 | 164278 | 104302 | 275 | 378808 | 3002216 |

Using [the source meter](../../scalar-cost/discovery.py), the original
support has 65 active lines and 488 tokens. The grouped and split modules
add 67 and 151 active lines, or 685 and 1,519 tokens respectively. Even
with fewer proof expressions, the additional support and replay remain
material. No performance promotion follows from this series.

## Sixteen members

The original plan and direct construction both reached the 240-second
proof limit on the same compiled input modules. The grouped proof
stopped after 212.150 seconds with two reports of the same recursion
depth limit. These three outcomes establish no program result.

The split route completed the same `Certified` target under the original
options in 191.505 proof seconds, 2,128,959.634 sampled proof heartbeats
and 1,653,440 peak KiB. The grouped and split tactic modules took
0.766 and 1.016 seconds to compile. The link, independent execution witness
and 11-root audit took 1.667, 1.868 and 7.880 seconds. The handler returns
24. The witness proves the exact 32 events. Swapping destructor entries
is impossible. Claiming 25 failed at the result type. The named kernel
check acknowledged nine local modules in 68.528 seconds at 1,352,464
peak KiB, with 2,838 imports resolved. The separate reader checks the
input cutoff, the new command and object receipts, the source and target,
and all nine acknowledgements. There is no other finished 16-member
proof against which to compare elaborated terms.

The outer caller uses 3,480 distinct expressions and has depth 314.
All 616 values in the 1,034,824-byte proof object include 582 theorems,
33 intermediate memory definitions and the expected result definition.
The scoped expression sums for types and bodies are 1,111,308 and 712,868,
with maximum depths 544 and 568. This new route establishes the result
at 16. The paired series still has a missing comparison there.

## Commands

Keep the original `prefix` sample directory and its catalog and support
from [the generator](README.md). The command accepts a successful planned
sample or an identified proof timeout after all six predecessors. Both
need the exact source and translated objects. A prior `Proof.olean`,
if present, is only an argument to the later statement comparison. It
cannot supply a theorem to the new proof. The first command below applies
only to a timeout. For each alternative choose an unused external
`record` path and use Bash.

~~~bash
src=verification/deterministic/stress
export LEAN_NUM_THREADS=1
unset THESEUS_PROJECT LEAN_PATH LEAN_SRC_PATH
python3 -IB -W error "$src/test_timeout.py" "$catalog" "$sample" prefix 16 lazy --support "$support"

size=16
method=split
params=("$catalog" "$sample" "$size" "$method" --support "$support" --record "$record")
python3 -IB -W error "$src/prefix/variant.py" "${params[@]}"
python3 -IB -W error "$src/prefix/test_variant.py" "${params[@]}"
python3 -IB -W error "$src/bodies.py" "$record/result.json" Proof
python3 -IB -W error "$src/test_bodies.py"
~~~

Choose `grouped` for the waiting comparison. For the four-member sample,
omit the timeout reader, use `size=4` and the matching paths. To read the
original observations, supply `report.json` or `pair.json` to `bodies.py`
with the same `Proof` selector. The counter checks recorded paths and
digests and reports sizes from the logged terms. It gives no proof credit.

For a censored original only, `method=eager` requests the missing direct
proof. On the two unsuccessful alternatives the producer exited with
status 1. Use the matching retained directory and add `--stop timeout`
for that eager attempt or `--stop depth` for the grouped attempt to the
[reader](test_variant.py). It checks the recorded failure stage,
predecessors, exact source, command, profile and log, rejects the other
failure kind and refuses further outputs. Do not run the cost reader on
a stopped proof.
