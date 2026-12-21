# Clearing one list while retaining another

In [list_interleaved.cpp](../../../examples/library/list_interleaved.cpp#L11)
the nonempty `pending` list is cleared while `records` holds two nodes.
Later `pending` receives another node. An early return from the successful
pop leaves both lists nonempty for destruction. The [original open
client](../../../Theseus/Applications/ChainCallerSample.lean) is used unchanged.

## What is checked

* [OpenClear](OpenClear.lean) selects `main` at slot 8 and the expression
  at path `[7,0]`. It opens the serialized public caller term, specializes
  the two outer arguments and requires a unique clear application with
  `Spec.invoke`, declaration `d13` and the exact source location.
  The kernel checks this subterm at a stated `Expression` type, including
  the original caller ledger and a cost of two. The open proof imports
  neither a provider nor the execution witness.
* [PaidClear](PaidClear.lean) installs the ordinary method. The
  postcondition retains the lexical frame, control stack and resources
  for an empty `pending`, output at 4 and nodes 26 and 10 of `records`,
  with values 53 and 17. Of 35 slots, exactly 11 remain present.
  The old node at 18–20 and spent slots 33 and 34 are holes. Charging
  only one slot would give size 34, excluded by `noDiscount`.
  `Frame.cover` and the ledger's presence law decide the live footprint.
  The arithmetic alone cannot establish reclamation.
* [Interleaved](Interleaved.lean) assembles `Spec` by cases. One route
  keeps the previous destructor. Its [audit](InterleavedAudit.lean)
  requires the existing `clearPath` there and excludes it from the open
  method and its priced application. This is the simpler control.
* [Destructor](Destructor.lean) uses receiver-specific dispatch during
  destruction. `walk` takes proved `Eval` and `Exec` effects valid under
  arbitrary continuations. It uses the same joint continuation, stop,
  progress and prefix laws for the nested clear. Initialization, both
  temporary permissions, cleanup, the entry word and storage retirement
  are explicit. The [local control](DestructorAudit.lean) has a valid
  receiver while another object dispatches to a base. It excludes global
  ordinary dispatch and an allocation permission without its element.
  That state is a local counterexample with no claimed reachability.
* [DualClear](DualClear.lean) installs the new destructor as well.
  The caller proof must reach both joint derivations and exclude the
  original invocation, `clearPath` and `endPath`. [JointResults](JointResults.lean)
  adds an independent witness and proves that the only outcome is 17.
  [JointComparison](JointComparison.lean) finally checks both paths
  against the old `Complete`, `VerifiedMain`, `NormalResult` and
  `OutcomeOf` equivalence types. It checks dependencies separately.
  Provider modules contain earlier declarations. Their proof terms are
  forbidden in the replacement where specified above.

## Reproduce

From a built checkout with the pinned Lean dependencies and current
framework objects, set `out` to a new absolute path. Use the two existing
native translations of IntList and the interleaved client.

```bash
set -eu
unset LEAN_SRC_PATH THESEUS_PROJECT
mkdir -p "$out/tests/framework"
export LEAN_NUM_THREADS=1 LEAN_PATH="$out"
for m in KernelDeps AuditModules JointDrain; do
  lake env lean -j1 -R . -o "$out/tests/framework/$m.olean" "tests/framework/$m.lean"
done
src=tests/framework/joint
set -- OpenClear Interleaved PaidClear InterleavedAudit Destructor DualClear DestructorAudit JointResults JointComparison
for m; do
  lake env lean -j1 -R "$src" -o "$out/$m.olean" "$src/$m.lean"
done
lake env leanchecker -v "$@"
```

The development checks used retained prerequisites. The six open, pricing,
installation and outcome modules produced 25 assumption reports, the two
destructor modules 12, and the final comparison 2. The three named replay
groups took 4.70, 1.85 and 0.85 seconds respectively. These are individual
observations, with repeated reports of some statements. They give no
comparative timing or full-library inference result.
