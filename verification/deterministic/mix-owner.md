# Nine proofs of the guarded owner client

The owner half of [combine](matrix/plan.json) uses the actual
[move client](../../tests/framework/guarded_move.cpp). Every row proves
`∀ {V}, Unique.Spec Campaign.program V → Automatic.Complete Campaign.program 27`.
This is an open proof including reclamation. See [the separate linked
exercise](guarded.md) for the concrete implementation and a witness.

## What changes

[MixOwnerMethod](../../tests/framework/plan/MixOwnerMethod.lean) replaces
the registered get adapter. The method needs the handle from
`(handle ∗ asset) ∗ siblings` and must return the asset and siblings
intact. Each invocation leaves a separate `Demand` goal for the exact
frame `siblings ∗ asset`. The local proof uses `Take.rule`, keeps the
caller continuation and history, and spends one receiver slot.
Both tests read the moved-from handle. The first skips the other read.
The second reads the live owner on the right.

The eager arm supplies the three splits by direct combinators.
[Structural replay](../../tests/framework/plan/MixOwnerCertificate.lean)
checks an occurrence deletion at index zero and permutes the remainder.
The three leaf links cover the handle, the asset and the sibling bundle.
Null handles still require the receiver. The certificate treats the
asset assertion as opaque even when it denotes the unit.

The [direct recipe](../../tests/framework/plan/MixOwnerReplay.lean)
and [combined recipe](../../tests/framework/plan/MixOwnerAll.lean)
each check five nodes with `cpp_reconstruct`. Entry has one child,
operation search leaves three splits, and each split closes separately.
The remaining arms execute those tactics directly. Only the named-tail
and typed-join routes change the comparison rule. See [the two-order
join](join.md) for the named and packet proofs. The combined recipe
uses the packet proof, checked splits and `cpp_share_terms`.

[Controls](../../tests/framework/plan/MixOwnerControls.lean) rule out
a singleton successor list at both actual comparisons and a certificate
selecting the pointee instead of the handle. After the bad recipe the
original goal can still be solved.
[MixOwnerAudit](../../tests/framework/plan/MixOwnerAudit.lean) checks
the original type, owner module, three direct uses each of the get
adapter and chosen split, two uses of the chosen guard, one skip and one
evaluated right operand. It checks positive and negative dependencies
per arm. The named-tail arm imports `JoinOwnerCompare` and thereby sees
old client proofs. Their use is forbidden throughout. The audit examines
the full arm, certificate and control modules and the three logical
declarations of the common method module. The timing tactic in that
module runs only during elaboration.

## One development observation per arm

[Terms](stress/Terms.lean) measures the compiled theorem body. Expanded
counts include repeated occurrences. Distinct expressions retain binder
scope. Depth was 46 and binder depth 7 throughout. The common theorem
type separately has 21 expanded and 19 distinct expressions. Bytes
count each complete arm object. Imports count distinct transitive modules
excluding that object, with the `Theseus` subset in parentheses.

| Arm | Module suffix | Expanded | Distinct | Bytes | Imports |
| --- | --- | ---: | ---: | ---: | ---: |
| Eager | [Eager](../../tests/framework/plan/MixOwnerEager.lean) | 30,891 | 1,194 | 57,888 | 2,520 (147) |
| Direct replay | Replay | 30,891 | 1,194 | 58,032 | 2,555 (182) |
| Structural | [Structural](../../tests/framework/plan/MixOwnerStructural.lean) | 30,891 | 1,194 | 57,992 | 2,524 (150) |
| Normalized | [Normalized](../../tests/framework/plan/MixOwnerNormalized.lean) | 30,891 | 1,194 | 58,048 | 2,842 (150) |
| Named tail | [Named](../../tests/framework/plan/MixOwnerNamed.lean) | 29,463 | 1,181 | 57,680 | 2,846 (151) |
| Typed join | [Joined](../../tests/framework/plan/MixOwnerJoined.lean) | 29,463 | 1,181 | 57,664 | 2,522 (148) |
| Structural and normalized | [StructuralNormalized](../../tests/framework/plan/MixOwnerStructuralNormalized.lean) | 30,891 | 1,194 | 58,152 | 2,846 (153) |
| Normalized join | [NormalizedJoin](../../tests/framework/plan/MixOwnerNormalizedJoin.lean) | 29,463 | 1,181 | 57,824 | 2,844 (151) |
| All | All | 29,463 | 1,181 | 58,048 | 2,882 (188) |

Keep the helper charges separate. The method module occupies 196,032
bytes. Its `call` proof has 31,534 expanded nodes and `direct` has 509.
The certificate module adds 78,432 bytes including 247 nodes in `links`
and 291 in `checked`. Among already compiled helpers, `namedGate` and
`namedTail` total 32,866 nodes. The packet arm's `gate`, `observe`
and `tail` total 51,094. Full dependency costs extend beyond those
selected bodies. The normalization pass reused 541 out of 557 eligible occurrences
in each direct arm using it and 515 out of 531 in the two packet arms
using it. The compiled counts within each family stayed unchanged.

Times below are milliseconds. Entry, search and the sum of the three
split applications are timed inside Lean. Search includes proof construction
through the open split goals. Recipe includes these inner measurements.
Sharing wraps the whole local proof, including any recipe. Compile and
replay are separate process wall times including startup and imports.
Their respective peak resident sizes are in MiB. Do not sum nested times.

| Suffix | Entry | Search | Splits | Recipe | Sharing | Compile | Replay | Peak compile / replay |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Eager | 13.3 | 1399.2 | 0.47 | — | — | 1896 | 1316 | 1430 / 989 |
| Replay | 13.3 | 1427.9 | 0.49 | 1514.1 | — | 2007 | 1321 | 1450 / 1002 |
| Structural | 13.4 | 1347.7 | 0.48 | — | — | 1842 | 1308 | 1434 / 983 |
| Normalized | 13.5 | 1393.6 | 0.46 | — | 1506.5 | 2058 | 1371 | 1681 / 1134 |
| Named | 16.1 | 1447.5 | 0.57 | — | — | 2033 | 1331 | 1683 / 1134 |
| Joined | 14.3 | 1413.2 | 0.45 | — | — | 1940 | 1288 | 1436 / 989 |
| StructuralNormalized | 13.8 | 1413.7 | 0.47 | — | 1525.7 | 2085 | 1314 | 1681 / 1135 |
| NormalizedJoin | 13.6 | 1378.1 | 0.45 | — | 1485.5 | 2035 | 1315 | 1687 / 1134 |
| All | 13.3 | 1390.9 | 0.52 | 1475.4 | 1568.7 | 2123 | 1314 | 1706 / 1147 |

The combined arm had the longest observed compilation. Its packet
proof shortens the caller but adds helpers and its sharing pass still
walks a large term. Keep the simpler default. These single observations
do not establish a speed difference or a gain under independent fresh
replay.

## Reproduction

Start in the project root with compiled framework modules. Put the
[join prerequisites](join.md) on the search path via an absolute
`support` directory containing `Program`, `JoinGate`, `JoinOwner`,
`JoinOwnerCompare` and `tests.framework.AuditParts` with its imports.
Use an unused absolute directory `out`.

```sh
set -eu
mkdir -p "$out"
export LEAN_NUM_THREADS=1
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH):$support"
src=tests/framework/plan
set -- Method Eager Replay Certificate Structural Normalized Named Joined \
  StructuralNormalized NormalizedJoin All Controls Audit
for suffix in "$@"
do
  name="MixOwner$suffix"
  /usr/bin/time -f '%M %e %U %S' lean -j1 -DElab.async=false -R "$src" \
    -o "$out/$name.olean" "$src/$name.lean"
done
lean -j1 --run verification/deterministic/stress/Terms.lean "$out"/MixOwner*.olean \
  "$support/JoinGate.olean" "$support/JoinOwnerCompare.olean"
for suffix in "$@"
do
  /usr/bin/time -f '%M %e %U %S' leanchecker -v "MixOwner$suffix"
done
```

All thirteen new modules passed individual replay against their imports.
The existing join and program objects were prerequisites. No imported
body receives new replay credit.
