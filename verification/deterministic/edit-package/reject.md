# Reject a changed literal at the provider

Use the trusted local tool and installed packages from the
[commuting edit](workflow.md). Set `wrong` to a new absolute directory
outside the packages. The test leaves both accepted installations intact.
At the root of the same Theseus checkout run

```bash
set -eu
here=verification/deterministic/edit-package
bash "$here/bad.sh" "$edited/tool" "$edited" "$wrong"
```

[BadSupply](BadSupply.lean) changes the commuted line to
`value = 2 + value;` and translates A, AB, ClientAB, BA and ClientBA.
Each readback must agree with the current headers. The five new objects
are checked before attempting the provider. The provider sees the same
`AccumulatorPublic` as the accepted build and the incompatible native A.
[BadControl](BadControl.lean) requires exit 1, an exact diagnostic at
`Accumulator.lean:111:39` and absence of the provider object. A different
error, timeout or successful compilation fails the command. The diagnostic
pin includes the Lean 4.37.1 metavariable numbers and line breaks.

[BadSites](../../../tests/framework/edited/BadSites.lean) sees only the
new native objects and verifier dependencies. It checks both original
and shifted method slots, signatures, field IDs and paths. The new literal
is at line 12, column 13 and the read at column 17. The prefixes link.
Each linked client reaches 8, refuting the universal result 7 in each
order. These are existence and refutation results. No assumption report
from the failed compilation supplies a proof. Only the eight named control
reports and the distinct control replay are accepted after rejection.

The development observation took 2,788 ms for the provider failure,
3,420 ms for the isolated controls and 2,003 ms for their named replay.
See the [independent reader](../package-audit/bad_supply.md) for the
19 raw commands and mutation tests. Use `RELINK="$edited"` and
`REJECTED="$wrong/rejected"`. The reader independently compares both
native texts and the logged commands. The Lean command requires no Python.
The check is specific to this source and the commuted proof.
