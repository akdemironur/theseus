# Composing acquisition, cleanup and exception boundaries

[LifetimeComposition](../../Theseus/Framework/LifetimeComposition.lean)
uses ports containing code, stack, exit and memory. A fragment retains
the actual `Segment`, an outside scope suffix with protected blocks and
a logical `Action` with the same endpoints and word. Composition needs
matching endpoints. Framing also keeps unrelated logical resources.
`splitScope` processes a known action prefix and its exact suffix for
any suspended exit. Its [segment lemmas](../../Theseus/Logic/SegmentCut.lean)
import just the execution segment rules. This keeps the guard example
outside the [lifetime dependencies](core-audit.md).
Renewal and cancellation have separate rules.

The acquisition proof records successful adoption before unwinding.
`Ordered` describes the real exceptional scope scans and registrations.
A sweep checks a nonescaping destructor before proceeding to the next
eligible ticket. `Ended` excludes a second entry into the old lifetime.
Physical deallocation requires separate evidence. The handler cut
includes the actual exception payload, the restored borrowed point at
the original generation and the released blocks. The failed receiver
and any unstarted members are excluded by block identity.

## Checked applications

The two declarations in
[CompositionExamples](../../tests/framework/lifetime/CompositionExamples.lean)
apply `compose_recovery` to the imported programs. Its matching and
constructor steps are in [CompositionMode](../../tests/framework/lifetime/CompositionMode.lean).
The user supplies the intended calls, exclusions, restored value,
answer, exception payload and dormant addresses.

| Program | Adoptions | Destructor entries | Handler payload | Restored | Return |
| --- | --- | --- | ---: | ---: | ---: |
| [Child failure](../../examples/library/member_failure.cpp) | Reset 3 | Reset 3 | 2 | 40 | 42 |
| [Body failure](../../examples/library/body_failure.cpp) | Outer 3, Inner 4 | Inner 4, Outer 3 | 7 | 31 | 24 |

[CompositionActive](../../tests/framework/lifetime/CompositionActive.lean)
exposes an actual step into Inner's destroying phase. Outer remains live
and pending while Inner runs. Inner remains allocated at entry. The
old generation cannot be entered twice. The proof follows the body,
the return and the next destructor through the failed parent's cleanup.

[CompositionRuns](../../tests/framework/lifetime/CompositionRuns.lean)
derives a segment to the common result. Every finite prefix of the
all-choice relation extends with the remaining word. Existence follows
by live progress. The two fixed interpreter walks independently identify
the exact events. [CompositionAudit](../../tests/framework/lifetime/CompositionAudit.lean)
joins them to the universal proofs, preserving the original
`Failure.Verified` and `VerifiedMain` judgments.

[LifetimeBoundary](../../Theseus/Framework/LifetimeBoundary.lean)
records an ordered cleanup plan indexed by each intermediate memory.
It derives pending jobs, observations and a checked drain.
[BoundaryApplications](../../tests/framework/lifetime/BoundaryApplications.lean)
checks the strict and gate barriers with the exact termination reason,
plus the permitted and declined handlers returning 38 and 34. No
post-stop reclamation is inferred.
[BoundaryRecovery](../../tests/framework/lifetime/BoundaryRecovery.lean)
replays retirement of the younger scalar followed by Restore on both
return and throw. The linked recovery client admits exactly 38 and 193.
These results use the existing open client and a separately assembled
provider. The two-use schedule is specific to that provider.

Controls include swapped or missing actions, failed and unstarted
objects, a stale generation, invalid placement, lost owner, wrong
handler, escaping cleanup, erased stop and a wrong history at the
same return value. The supported recovery procedure relies on checked
source-specific leaves. It does not derive a general destructor proof.

## Focused commands

Use the pinned project with the Recovery, Stop and Restoration
dependencies available and set `d` to an unused absolute path.

```sh
set -eu
export LEAN_NUM_THREADS=1
mkdir -p "$d/tests/framework" .lake/build/lib/lean/Theseus/Framework
for m in LifetimeComposition LifetimeBoundary
do
  f=Theseus/Framework/$m
  lake env lean -j1 -R . -o ".lake/build/lib/lean/$f.olean" "$f.lean"
done
lake env lean -j1 -R . -o "$d/tests/framework/KernelDeps.olean" tests/framework/KernelDeps.lean
src=tests/framework/lifetime
export LEAN_PATH="$d"
set -- CompositionMode CompositionExamples CompositionActive CompositionRuns \
  CompositionWitness CompositionControls CompositionAudit BoundaryMode \
  BoundaryApplications BoundaryRecovery BoundaryLink BoundaryControls BoundaryDeps
for m in "$@"
do
  lake env lean -j1 -R "$src" -o "$d/$m.olean" "$src/$m.lean"
done
lake env leanchecker -v Theseus.Framework.LifetimeComposition \
  Theseus.Framework.LifetimeBoundary "$@"
```

The focused checks validated 62 named reports and 19 transitive
dependency conditions. The one-thread module checker acknowledged
15 modules in 18.55 s on the development objects. Compilation costs
of the search procedures remain separate from this observation.
