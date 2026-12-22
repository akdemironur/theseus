# Active AB consumer and its predecessor

The [supplement](scope.py) reports a separate public development application
row for the B1 [invocation comparison](../../b1_invoke.md). The earlier
[application table](../applications.json), launcher and source prices remain
tied to their original modules. The two callers define the same public Lean
names and require separate roots.

Run the source check from the checkout. It launches no proof process.

```sh
p=verification/deterministic/applications/costs
python3 -IB "$p/scope.py" --details
python3 -IB "$p/test_scope.py"
```

An optional `--pair "$translations/pair"` checks the exact 13
[previously specified translation digests](translations.json) and adds a
separate generated line and token count. Omission leaves `pairPrice` null.
The source set under review is
`0cbd6947b7695de9575e4a76f3c58a2133f9b03a1478651cc27bb413afa0d402`.

## Checked application

The active [open worker](../../../../tests/framework/invoke/ScopeCombined.lean)
uses `forward.requiresPair ab` and `forward.answer`. The
[projection](../../../../tests/framework/derived/owners/PairedPublic.lean)
decodes the entry body. Its update count, result, payload, object
locations, cleanup order and total room depend on the parsed shape.
The [installer](../../../../tests/framework/invoke/InstallScopeCombined.lean)
uses the selected constructor and field, the outer lifetime, existing
method providers and the transported destruction proof.
The [audit](../../../../tests/framework/invoke/AuditScopeCombined.lean)
checks the exact old contract by propositional equality, the decoded
entry, the result 7, room for 19 slots and destruction at 11 before 6.
It checks proof dependencies separately. Earlier literals remain visible
through the imported `CombinedClient` support. The audit excludes their
use by the generated proofs. It also excludes the completed alternative
client and the competing header order.

With the prespecified dependencies in the prepared search path, the active
launcher command for this row is

```sh
lake env lean -j1 --run tests/framework/invoke/active/One.lean combined "$out/combined"
```

The launcher needs a new output directory. Its open and installed workers
are elaborated independently of the explicit export arm. The explicit
source is derived from those exports. Use `--scope` on the three downstream
evidence commands in the B1 workflow. The original CLI defaults preserve the
earlier invocation inventory. The focused development run used the active
launcher on 51 prepared flat objects. Both forms matched eight endpoints
and replayed ten named modules each. The independent reader checked 11
child records per arm including replay. It matched the declarations and
dependencies of all five open roles and four installation roles. This is
development evidence only.

## Price at equal endpoints

Whole-file unmarked Lean tokens, using [the existing meter](count.py).
The two proof scopes include their respective launcher, proof workers,
four shared helpers, independent audit, dependencies and both providers.
Overlap is counted once within each scope. The rows below overlap.

| Scope | Earlier | Active |
|---|---:|---:|
| Consumer and installer | 319 | 125 |
| Four shared helpers | 5,974 | 5,974 |
| Launcher | 3,016 | 2,999 |
| Audit and three checking modules | 1,677 | 2,353 |
| Proof scope with imports | 491,240 | 494,903 |
| Application evidence files | 9,374 | 9,924 |
| Declared application files | 17,176 | 30,431 |
| Extended application scope | 563,753 | 574,311 |

The smaller commands come with **3,663 additional Lean tokens** at the
proof boundary. The proof sets share 480,745 unmarked tokens and 4,321
checked-in generated tokens. Nine removed files account for 10,495
unmarked tokens and fifteen added files account for 14,158. The added
files include all eleven derived support modules, totaling 9,774 tokens.
The copied launcher is charged in full even though most of it is identical.

The [line review](scope.json) partitions each of these fifteen added files.
Endpoints are inclusive from line one. Codes s, h, z, p, a, c, m, r and i
denote setup, hints, audit, proof, adapter, specification, model,
representation and invariant. This partition yields 7,180 mechanical
and 9,212 authored tokens in those files. The comparison leaves the
unclassified shared sources and earlier application review untouched.

The extended scope adds both historical order results, the original
diagnostic controls, support, tools and native inputs. The controls import
the earlier worker. They are excluded from the active proof closure.
Both extended scopes use the same current diagnostics and measurement
tools. Each includes 5,951 generated Lean tokens, 930 tokens of C++
and 68,444 of Python tooling separately from the table. Two Lean probe
files contribute 987 tokens within the table. `pricingOnly` reports
the additional readers and their tests. Data files are listed by bytes.
The active declared scope also includes its launcher and derived support.

The reader traverses local source imports. It does not charge the Lean
distribution, external packages, build environments, source generation,
or actual execution time. The optional development check matched all
13 generated translations by digest. They add 18,846 lines and 196,230
generated tokens, separate from the handwritten totals above.
The [optional preparation scripts](../../../../tests/framework/invoke/active/README.md)
add 252 lines of Bash and 65 lines of shell tests, plus 67 input hashes.
They are separate infrastructure. No compilation time for this recipe is
included in the worker observation.
No conclusion about productivity follows from these source totals alone.
