# Recording independent proof attempts

Use this opt-in measurement driver for external, single-header cases with a
normal integer result. Ordinary application verification uses
`scripts/theseus-verify`. Read [the comparison protocol](FrameworkProtocol.md)
before fixing a round. The driver preserves two distinct snapshots. First
freeze the case list, inputs, predictions, controls, contracts and required
theorem types. Then freeze the exact proof attempts before invoking the
native importer or Lean. Publish the snapshots with their hashes and keep
the original attempts when a later round needs more assistance.

## Try the development fixture

Run from a built checkout. This creates the existing one-update reference
stress fixture in an empty directory. The proof uses `_fit` for its unused
range binder under the warning policy. Its theorem type is unchanged.

```sh
set -eu
d=$(mktemp -d)
meter=scripts/framework_evaluate.py
python3 scripts/evaluation_smoke.py "$d"
python3 "$meter" freeze "$d/source" "$d/frozen"
python3 "$meter" prepare "$d/frozen" "$d/proofs" "$d/attempt"
python3 "$meter" run "$d/attempt" "$d/first"
python3 "$meter" check "$d/attempt" "$d/first" --complete
```

Keep the entire output directory. Each command that writes a snapshot or
run requires a new destination. Without `--complete`, a checked record of
a failed proof is a successful measurement. The exit status alone never
certifies a case. `check --complete` also requires all positive groups and
all expected control outcomes. Read `summary.json` for the counts and
per-group outcomes. Logs, source-level Lean obligations, timing profiles,
artifacts, audit inputs and the exact command ledger are stored in
`CASE/MODULE/`. Every nonblocked group has `stages.json`. Failed groups
block only their dependents. Import failures still count.

For tests of the driver itself, use a second empty destination.

```sh
python3 scripts/evaluation_smoke.py "$(mktemp -d)" --test
```

This checks the successful round, a synthetic unresolved body obligation,
a false witness type that elaborates but fails the audit, continued checking
of an independent client, an indirect implementation import through a
helper, an assisted completion and a recheck. It rejects
changed inputs, totals, credit, controls, artifacts, audits and replay
ledgers. The altered observations live in separate copies.

The following additional development test runs two cases through the same
inventory. One combines the reference stress increment with the existing
award operation. It checks a public typeclass instance, two independent
providers, both contracts in one caller and an arbitrary-length chain
of reference contracts under a representability bound. The other is the
thermometer example from `tests/framework`. Its body uses an explicit
observation proof and its client proves the stronger cleanup judgment.

```sh
python3 scripts/evaluation_interfaces.py "$(mktemp -d)" --test
```

## Case inputs

The smoke fixture emits complete examples in `source/cases.json` and
`proofs/plan.json`. A source directory contains `cases.json` and one
subdirectory per case ID. The JSON has a nonempty `round` name and a list
`cases`. Supply every selected case at once. Keep provenance, the
independent oracle, the specification, controls, generator code and seed
records in the corresponding directory. The driver hashes every file,
including auxiliary material. Keep a clean tree with ordinary files and
directories. Accepted suffixes are `.hpp`, `.h`, `.cpp`, `.md`, `.txt`,
`.json`, `.lean`, `.py` and `.rs`. Include project-local quoted C++ paths.
Each linked program has its own case. To combine providers, include the
unchanged component headers in an umbrella header in fixed order and
include that header from the program. The native `--link` uses one header.
`Header.Linked` checks a function and record prefix, so two disjoint
headers generally cannot be independent prefixes of the same program.
Use the umbrella import for every body, distinct body groups for each
provider and one exact linkage certificate. Keep all implementation
modules unavailable to the open caller.

| Case field | Meaning |
| --- | --- |
| `id`, `family`, `shape`, `source` | Unique simple directory name, grouping, structure and provenance text |
| `spec`, `oracle` | Paths to the written specification and independent prediction file |
| `namespace`, `answer` | Lean namespace and exact signed integer result |
| `header`, `program` | Arrays of module name, local declaration name, source path and optional importer arguments |
| `groups` | Object keyed by local Lean module name, one file per group |

The arrays `["Library","library","adjust.hpp"]` and
`["Program","program","case.cpp"]` request the native library and linked
program. The driver supplies `--library` or `--link` automatically. Append
`--declarations`, `--include DIR` or `--instantiate FILE` where applicable.
Use `--external SYMBOL` only in the program array. All module names and
local declaration names are simple identifiers. Use a distinct name per
local module. The generated audit module reserves `Inspect`.

Each group has a `role`. Each positive proof group also has a local
theorem `name`. Use at least one `body` and one `control`, and exactly
one each of `client`, `link`, `safety` and `witness` per case. To measure
independent callers of the same library, use a separate case for each.

* For each body or client, supply `type` as a one-line Lean type and
  `requires` as nonempty fully qualified declaration names. The audit
  elaborates this type inside the case namespace with `Lean`, `Theseus`
  and `Theseus.Logic` open. It requires definitional equality with the
  actual theorem type. Include all binders, conditions, resources, effects
  and exclusions. A body must use the native library and `Header.Linked`.
  A caller must use the program and `VerifiedMain` by default. With
  `"judgment":"complete"`, require `Theseus.Framework.Automatic.Complete`
  and its conversion via `Complete.verified` in the link. For a combined
  client, list each public contract declaration in `requires`.
* The link must supply an exact `Header.Linked library program` theorem,
  named `header` by default. Set the group's `header` field to choose
  another name. The linked verification must use this certificate, all
  body and client claims, both native imports and `VerifiedMain`. Its
  exact target allows only the planned normal result. Safety must derive
  `NormalResult` through the linked verification and adequacy. The
  independent witness must establish the corresponding `OutcomeOf` via
  interpreted execution and `initial_sound`. Any named proof can specify
  additional `requires` or `ban` dependencies.
* A `contract` group is a frozen definitions-only Lean file. Put
  additional lemmas in charged modules. Declare each instance in the
  group's `instances` array in source order, for example
  `{"role":"contract","instances":["unitShift"]}`. Use named
  `instance unitShift : Shift := …` declarations in the case namespace.
  Frozen definitions and instances have no tactic proofs or source
  imports. Every helper is audited. Include the instance's qualified name
  in a consuming theorem's `requires` to check actual use.
* A `law` is a separately checked, charged mathematical theorem with
  `name`, `type` and `requires` like a body. Supply a `lemmas` or
  `interactive` module in the proof plan. Laws may use public contracts
  and other mathematical help. They must be independent of the library
  and executable imports and the body and client proofs. A client importing
  a law must account for that assistance. State symbolic domains, resource
  requirements and composition properties explicitly. A mathematical law
  alone cannot satisfy a required C++ operation proof.
* A `control` group is a frozen
  negative Lean file with a nonempty `expect` array of nonblank diagnostic
  substrings. Require exactly one unsolved-goals error. Its last goal must
  contain the last substring. Any additional error, including a tagged Lean
  diagnostic, or a timeout invalidates the control.
* Freeze only contract and control Lean files alongside the sources.
  Keep body, law, client, link, safety and witness files in the proof directory
  with the same case ID and module names. Use one ordinary import per line.
  Prerequisites come from local imports, including transitive helper
  imports. Available external imports are the Framework and Logic trees,
  Header, Examples and Library.Execution under Theseus.

An example of the entire plan for the fixture follows.

```json
{"Sample":{"Proof":"specifications","Caller":"contract",
           "Link":"interactive","Safety":"interactive","Witness":"interactive"}}
```

`specifications` on a body and `contract` on a client require a dedicated
one-theorem module using the public invocation. Additional plan entries
introduce separate supporting modules. Use `invariants`, `lemmas` or
`interactive` for these and any proof depending on them. An importing
group must declare at least the level of all its prerequisites. The plan
records the permitted input class even when the proof did not use all
available assistance. The input ledger gives file hashes, physical lines
and lexical tokens. Direct invocation and statement tokens are counted
separately. Additional application-specific emitters, laws and hints must
be included and charged under the comparison protocol.

## Rechecking and assistance

Use the same attempt snapshot for a new engine. A recheck validates
the earlier evidence and requires all source, metadata, annotation and
proof bytes to match. To supply additional annotations or proofs, prepare
a new snapshot explicitly linked to the previous complete ledger. The
original source freeze is unchanged. For example, continuing the fixture
session with an unchanged proof copy gives these two distinct labels.

```sh
python3 "$meter" run "$d/attempt" "$d/recheck" --recheck "$d/first"
python3 "$meter" check "$d/attempt" "$d/recheck" --recheck "$d/first" --complete
python3 "$meter" prepare "$d/frozen" "$d/proofs" "$d/next" --after "$d/first"
python3 "$meter" run "$d/next" "$d/assisted"
python3 "$meter" check "$d/next" "$d/assisted" --complete
```

First attempts require the engine recorded at source freeze. To reproduce
that exact check, use the original checkout and CLI. The harness pins the
Lean source tree, CLI, measurement helpers, dependency traversal, toolchain
files and budgets. It assumes a matching clean build. The report records
combined elaboration and kernel time, fresh replay, profile units when
available, RSS, artifact sizes and the sum of timed stages. Each invocation
uses one Lean worker, the 25 million heartbeat command budget and 240 s
per stage. A separate project and dependency build is outside these times.

Only first-pass direct invocations in complete cases receive automatic
credit. A successful group still has its own checked status if another
group failed. A recheck or assisted run gets no first-attempt credit.
The declaration audits check all helper closures and origins, import
barriers, the axiom allowlist and the public boundary. The source filter
is conservative. Review helper definitions and registrations before
crediting a new representation. The harness assumes trusted project files
and a publicly pinned first snapshot. It cannot enforce chronology across
unpublished directories, decide semantic eligibility or establish
independence of a handwritten oracle. Native execution, search completeness,
generator diversity and the broader acceptance suite require their own
evidence. The driver itself only uses the native importer.
