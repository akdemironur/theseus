# Comparing eleven public applications

Inspect the [plans](b1_apps.py) and the [independent source checks](b1_app_projection.py)
from the repository root. Add `--targets` to see each Lean target and its SHA-256.

```sh
v=verification/deterministic
python3 -IB -W error "$v/b1_app_projection.py" --controls
python3 -IB -W error "$v/test_b1_apps.py" -v
python3 -IB -W error "$v/test_b1_resolver_public.py" -v
```

The inspector uses a synthetic revision and checks the graph in memory.
It checks application results, selected declarations, imports, local order,
observer positions, commands and token charges. Ten mutations exercise
these checks. The [resolver](b1_resolver.md) uses one owner per arm and
requires 21 ordering edges between the diagnostic jobs.

## Which claim each pair checks

The [application ledger](applications/README.md) describes each input.
The explicit and opt-in arms refer to the same program and result.
Only five opt-in arms use the [single invocation](b1_invoke.md).
The remaining comparisons measure other forms of assistance.

| Case | Allowed normal returns | Refuted return | Single invocation |
|---|---:|---:|---|
| Award | 42 | 39 | yes |
| Erase | 17 | 18 | yes |
| Reverse | 42 | 41 | |
| Queue | 0 | 1 | yes |
| Growth | 42 | 1 | |
| Unique | 20 | 10 | yes |
| Tree | 3 | 4 | |
| Failed body | 24 | 25 | |
| Search | 1 | 2 | |
| FIFO | 0 or 1 | 2 | |
| Combined | 7 | 8 | yes |

Each `AppProof` exports `proved`, `safe`, `reach`, `result` and
`wrong`. For sequential programs the exact outcome theorem uses both a
linked `VerifiedMain` and an independent execution. On FIFO it covers
completed paths in the supported parallel semantics and witnesses
both replies. No fairness guarantee follows.

Lean checks the proof dependencies. The open client must avoid the
selected installation. The link must use the client and that installation.
The witness must avoid both. A control forbids the installation on
the link and must fail for that reason. Combined shares `specAB`
between routes and requires the opt-in client to use its own installation.
The structural reverse proof uses an entry fact from the legacy link.
Its source is charged and both routes forbid the legacy deployment.
Shared files, in particular on Tree and FIFO, limit timing attribution.

## Omission and repair

Each [diagnostic pair](applications/paired.md) starts with the two omissions
and ends with a repair. Source masking preserves line numbers. The blind
module excludes the repaired declaration. The repaired module excludes
the blind probes. A separate observer checks the parent application
after each repair. The Award pair includes the moved expression as a
supplement. The reader checks the raw observations, the ordered parent
digest and controls for a different site, conflated cause, false
refutation or additional goals. These scripted tests do not measure
human usability.

## Development check

All 57 generated targets elaborated with Lean 4.37.1 and received
individual module acknowledgements in 44 named kernel checks. The
22 public endpoints printed 110 approved axiom reports. Across the
eleven diagnostic pairs, the reader identified eleven missing
preconditions and eleven missing rules, zero extraneous goals
and eleven completed repairs. The observer reproduced the pinned
parent digest. All 48 altered diagnostic reports were rejected,
including the eight for the supplemental moved expression.

These checks used a development pool of 1,000 pinned support objects.
They establish the target proofs over those imports. The pool includes
dependencies shared across arms, so this check cannot establish
isolated installation or a timing comparison.

## Accounting

| Row | Arms | Planned commands | Local compiles | Translation pairs | Known gross tokens |
|---|---:|---:|---:|---:|---:|
| Public | 22 | 387 | 255 | 33 | 245,482 |
| Diagnostics | 22 | 237 | 130 | 14 | 88,232 |

The union by path and content has 170,079 known tokens. Charges include
inactive siblings in local files. They exclude translation output and
SDK preparation. The header scan finds 864 candidate project SDK
modules. It cannot identify the actual binary imports.

The supervisor supplies authenticated inputs, commands, SDK digests,
setup costs, tools and time bounds. `produce` stops at the first failed
stage. `check` independently reconstructs the files, checks native
readbacks, rejects object shadowing, reconciles closure and replay,
and charges the elapsed time outside commands. The joined result keeps
`acceptance` false. A supervised measurement still needs the full
dependency builds, timed commands and independent review.
