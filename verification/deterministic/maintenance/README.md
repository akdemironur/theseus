# Maintenance envelope for the two public edits

Use the trusted, built project and the public [pair](../pair/README.md),
[transport](../pair/transport.md), [edit](../pair/edits.md),
[reuse](../pair/reuse.md) and [receipt](../pair/receipts.md) directories.
Run from the project root on the pinned Linux development toolchain with
`/usr/bin/clang++-22`. Each destination must be a new external directory.
The receipt directory supplies the three compiled audit helpers under
`tests/framework`. Only the file supplied by `--candidate` is untrusted.

```sh
set -eu
tools=verification/deterministic/maintenance
python3 -I -B "$tools/maintain.py" "$ref" "$edits" "$proofs" "$reuse" "$receipts" "$fresh"
python3 -I -B "$tools/test_maintenance.py" "$fresh" > "$parent/data-controls.json"
python3 -I -B "$tools/maintain.py" "$ref" "$edits" "$proofs" "$reuse" "$receipts" "$retry" \
  --candidate "$fresh/envelope.json"
```

## Acceptance

The default lane has no prior receipt. A retry takes one canonical UTF-8
JSON object of at most 32 MiB. The checker compares exact data, first the
environment and native inputs, then the two proposals and finally the
complete proof record. A stale receipt fails with no acceptance marker.
Rerun the first command in a new directory for a fresh result. No command,
path, Lean source or object file is taken from a candidate. The only
payload offered to Lean is a literal tape equal to the independently
regenerated proposal. Each consumer checks the profile, actual ordered
rules, supplied resources, local premises and obligations.

* The driver captures all six native inputs and generated texts. Ordered
  include probes include misses. It checks exact fixed replacements and
  invokes the importer in six private directories. Both attempts to check
  the edited imports against the original sources must fail as stale.
* It recompiles the generated modules, the selection and occurrence
  comparison, the consumers, audits and open client. The generic
  [client](../../../tests/framework/maintenance/MaintenanceClient.lean)
  proves two observations under arbitrary ownership and caller frame,
  returning the same receiver resources with two retired slots and no
  additional events. The [link](../../../tests/framework/maintenance/MaintenanceLink.lean)
  covers both original and edited versions. Replacing the A getter body
  and adding a second B binding each defeat the corresponding selection.
* The [inspector](../../../tests/framework/maintenance/MaintenanceTrace.lean)
  checks caller independence and records the actual policies, losing
  candidates, positions, retained paths, missing lookups, definitions,
  public types, axioms, project term edges and ordered import edges.
  Named kernel replay is mandatory. The profile covers the signed raw
  pointer iteration and the two reset branches at the original scopes.
* `events.jsonl` records each command, status and elapsed time, stale
  readbacks, tape origin, changed spans and declaration indices, retained
  effects and new sibling charges. `logs` holds arguments, effective
  environment and output. `checked.json` is written last. A changed
  dependency invalidates both subjects conservatively. No checking,
  search or build steps are credited as avoided.

The trusted base includes the pinned executables, package objects, built
Theseus libraries and prior development proof dependencies. Build these
from current source before using the command. The SHA-256 fields flag
changes in those inputs. They cannot establish proof validity or replace
the checked imports, elaboration and replay. Exact source text is recorded
for the project import closure. External libraries have ordered import
edges, object identifiers and project pins. The command makes no claim
to capture arbitrary tactic reads. It always reruns the consumers.

The development check exercised the fresh command and the data controls.
The latter compare a relocated literal, malformed inputs, independent
changes and a cumulative series against the same validation function.
They modify inert records, including source text, proof edges, priority,
toolchain and ownership. These are invalidation tests. Only the fixed
edits and the Lean control statements have semantic checks. The full
external retry, additional compiled edit histories, ordinary warm Lake,
editor snapshots and paired measurements remain untested.
