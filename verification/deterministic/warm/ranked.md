# Consume the original ranking equality inside a changed parent

The [Lake experiment](README.md) measured explicit visits to an ordered
rule table. The local proof also supplied `Plan.Checked.fresh` by reflexivity.
Checking that term can reduce the old resolver. A zero count in the visit
instrumentation does not exclude that work.

[RankCount](../../../tests/framework/ranked/RankCount.lean) and
[RankReset](../../../tests/framework/ranked/RankReset.lean) prove equality
of the old resolution and the explicit answer before either parent changes.
Each theorem mentions only the original world and receipt. Both edited
arms receive the same opaque theorem. All branch reasoning stays inside
the parent. The policy for the current world is checked separately through
[trace coverage](../../../Theseus/Framework/Revalidate.lean). An unchanged
ordinal alone is insufficient.

## Reproduce the focused comparison

Use the existing `original/.lake/build/lib/lean` from the public
[development comparison](README.md) as `base`. Supply `helpers` containing
`tests/framework/{KernelDeps,AuditModules,AuditParts}.olean` and `client`
containing `MaintenanceClient.olean` from the [observer check](../choice/observer.md).
Use direct absolute paths and choose an unused `out` outside the checkout.

```bash
set -eu
here=verification/deterministic/warm
python3 -IB "$here/ranked.py" "$base" "$helpers" "$client" "$out"
python3 -IB "$here/check_ranked.py" "$out"
python3 -IB "$here/test_ranked.py" "$out"
```

The adapter links only the dependency files, excluding both earlier
Measured modules. It requires trusted local binaries and the same support
closure. Both translations are already present. It compiles the ranking
equalities, the two original parents with those equalities and then the
new declarations in independent directories. Each arm reopens the same
getter at its new method selection. The declaration arm explicitly ranks
the alternatives and elaborates the original branch. The subproof arm
reads both the decisions and the actual local proof, then checks the
changed sibling independently. Each set of modules has its own named
replay. The static reader covers the inputs, exports and command counters.
The Lean statement checks, audit commands and named replays are distinct.

## What the new evidence shows

The [shape audit](../../../tests/framework/ranked/RankAudit.lean) requires
the exact old theorem applied to the bound argument at zero-based field
9 of `Plan.Checked.mk`. It checks the declaring module, statement and
consumption through argument 8 of `exchange`. It inspects the remaining
evidence for resolution dependencies. Two alternative terms still type
check. One uses reflexivity. The other mentions the certificate in an
unused let and returns reflexivity. The audit rejects both for each
application. This establishes the proof shape. It does not trace every
reduction of the Lean kernel.

The [retention audit](../../../tests/framework/proofdata/Retained.lean)
independently checks that the changed parent used the exported lambda.
Count's miss and Reset's null case have serialized sizes 9,978 and 46,182
bytes. The getter audit checks the twice-read links and rejection controls.
[Policy controls](../../../tests/framework/ranked/RankControls.lean)
retain the translated program and original table length. Count gains
a preferred applicable comparison with the old winner still at index 1.
Reset loses a lifetime requirement at the same name, ordinal and charge.
Both changes preclude a successful match. Both ordinary edits pass.

## One observation per parent

Numbers below are raw Lean heartbeats. Validation and reading are included
in elaboration. Kernel checking in the command counter is shown separately.

| Parent | Arm | Visits | Search | Read | Validation | Elaboration | Checking |
|---|---|---:|---:|---:|---:|---:|---:|
| Count | Declaration | 6 | 398,119 | 0 | 176,200 | 11,342,058 | 1,091,232 |
| Count | Subproof | 0 | 0 | 32,018 | 1,010,099 | 10,979,353 | 1,096,824 |
| Reset | Declaration | 2 | 932,324 | 0 | 1,168,333 | 8,167,899 | 1,207,754 |
| Reset | Subproof | 0 | 0 | 131,531 | 1,578,906 | 6,202,848 | 1,156,448 |

Count saves 362,705 parent elaboration heartbeats and Reset saves
1,965,051. Those savings include validation increases of 833,899 and
410,573 respectively. Six controls mutate the recorded evidence.
Getter elaboration is 1,604,031 versus 1,603,536 for Count
and 1,154,779 versus 1,154,399 for Reset. The original certificates cost
0.47 and 0.55 seconds to build, with 0.86 seconds of combined replay.
Original parent compilation took 1.13 and 1.04 seconds. Exporting the
two children and getters took 1.63, 1.83 and 0.91 seconds. Edited parent
and getter compilation took 1.92 and 1.63 seconds for declaration reuse
and 1.83 and 1.41 seconds for subproof reuse. Separate named replays of
the edited modules and their audits took 2.99 and 3.55 seconds. The
subproof arm also paid for structural audits. These are single-process
development checks outside Lake. They give no paired median, rebuild
threshold or end-to-end speedup.
