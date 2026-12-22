# Proof size on six public stress cases

The [queue](queue/README.md), [guard](branches/README.md) and
[failed constructor](prefix/README.md) generators cover four axes at
1, 2, 4, 8 and 16, with an eager and a planned route. This gives 40
input recipes before repetitions. The first six samples have both proof routes.
[Three more guard depths](paired.md#guard-depths-4-8-and-16) also have
both routes. [Additional sizes](scaling.md) bring the total to 19 of 20.
The table measures the compiled `Stress.provider` for guards
and `Stress.caller` otherwise. The caller in the last two rows proves
the failed constructor certificate on the selected program.

| Input | Plan nodes | Expanded occurrences | Distinct in scope | Depth | Binders | Proof.olean bytes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Calls 2 planned | 5 | 12,359 | 1,124 | 53 | 3 | 56,240 |
| Live 2 planned | 6 | 21,705 | 1,449 | 61 | 3 | 67,728 |
| Guards 1 planned | 5 | 3,593 | 505 | 27 | 6 | 76,040 |
| Guards 2 planned | 11 | 5,955 | 702 | 32 | 7 | 99,616 |
| Members 1 eager | 0 | 1,277,069,721,623 | 3,570 | 272 | 9 | 211,720 |
| Members 2 planned | 4 | 148,831,677,248,013 | 4,797 | 350 | 9 | 269,608 |

The release and handler proofs refer to the evolving memory in many
implicit arguments. Counting the syntax again at each use would be
prohibitively expensive. In the two-member proof a single `Memory.enter`
application with six incoming positions contributes 21,741,161,446,805
extra occurrences. Neither this count nor the difference between rows
measures how often Lean executed an operation. The two member counts
also use different proof routes. There is no causal speed comparison.

## How to read the measurements

[Terms.lean](Terms.lean) reads each object directly and measures every
declaration type and available value, including private and opaque
payloads. The table uses only the value of the named theorem. Each Lean
expression constructor counts once plus all its children. A leaf has
depth one. Only the body edge of a binder increases binder depth.
Constants remain leaves. There is no substitution, unfolding or counting
of the internal nodes of a universe level. The object size covers the
whole module with its metadata.

The observer memoizes by structural expression equality. For subterms
with free de Bruijn indices it also records the enclosing declarations
since the last closed term. A binder key retains its kind, type, name,
flags and any value. Closed subterms can be shared independently of
their surroundings. The table counts distinct scoped syntax within
one body. Definitional equality, identical representations up to binder
renaming and runtime sharing can give different counts.

[Multiplicity.lean](Multiplicity.lean) independently interns raw syntax
without context and propagates root path counts through each child
position. Its raw counts are 3,493 and 4,627 for one and two members.
Its expanded sizes and both depths agree with the table. The sum of
path counts equals the root's recursively calculated size. Another
check adds to the raw count the sum over reused nodes of their subtree
sizes times the number of additional incoming edges.

## Focused kernel checks

[observe.py](observe.py) validates a [receipt](receipts.md) before
reading its modules. It requires one body in the right module for each
audited theorem, checks the local paths resolved under `Audit`, then
uses the existing replay worker and verifies all target acknowledgements.
The six receipts contain 52 named theorem occurrences. All 43 requested
module occurrences were acknowledged. These include each local plan
when used. Prefix jobs use `CompositionMode` and `KernelDeps` as
precompiled dependencies. Counts include repeated names in separate
environments. No cross-case sharing is credited.

| Input | Resolved modules | Checked | Checked bytes | Kernel process seconds | Peak KiB |
| --- | ---: | ---: | ---: | ---: | ---: |
| Calls 2 | 2,895 | 7 | 2,587,264 | 3.741 | 1,163,096 |
| Live 2 | 2,895 | 7 | 2,587,184 | 3.589 | 1,165,444 |
| Guards 1 | 2,828 | 8 | 1,618,896 | 6.074 | 1,144,284 |
| Guards 2 | 2,828 | 8 | 1,679,800 | 6.048 | 1,142,808 |
| Members 1 | 2,835 | 6 | 1,600,688 | 3.490 | 1,158,044 |
| Members 2 | 2,836 | 7 | 2,649,768 | 4.744 | 1,155,936 |

Use the sample's existing catalog, output and support directories from
its generator guide. Run at the project root, with an unused external
`record` directory. The first example is for the two-member planned job.
The multiplicity command takes paths to the two original proof objects.

```sh
src=verification/deterministic/stress
export LEAN_NUM_THREADS=1
unset THESEUS_PROJECT LEAN_PATH LEAN_SRC_PATH
python3 -IB -W error "$src/observe.py" --record "$record" \
  "$catalog" "$sample" prefix 2 lazy --support "$support"
python3 -IB -W error "$src/test_observe.py" "$record"
lean -j1 --run "$src/Multiplicity.lean" Stress.caller \
  "$eager_one/Proof.olean" "$sample/Proof.olean"
```

The controls reject missing or crossed modules, wrong owners, impossible
sizes, ambiguous or omitted local imports and missing, extra or duplicate
acknowledgements. Retain `commands.json`, `terms.log`, `imports.log`,
`kernel.log` and `report.json`. Raw receipts stay unchanged. The timings
cover one local module check per case on a shared host. A full dependency
replay, all paired trials, search and reconstruction breakdowns, and a
complete assessment of proof and import costs remain open.

## Catalog revisions

The [queue](queue/README.md) and [branch](branches/README.md) generators
pin all of [LogicDependencies.lean](../../../tests/LogicDependencies.lean).
The [prefix](prefix/README.md) generator pins
[LifetimeComposition.lean](../../../Theseus/Framework/LifetimeComposition.lean),
whose import changed from `Theseus.Logic.Guard` to `Theseus.Logic.SegmentCut`.
Each catalog includes its own generator's digest and source counts.
The later [coverage update](../core-audit.md#current-module-coverage)
changes the input pins in Queue and Branches. It leaves the extracted
dependency walk and all catalog entries unchanged.

| Catalog | Entries | Current SHA-256 |
| --- | ---: | --- |
| Queue | 20 | `4309c2ba01a709e63f50eadc2e5705211b19f3c7d49f8fc60e88d41cec8e7807` |
| Branches | 10 | `89fe477329e7a02123ede8b93931888148406e509b29b0a5dc2883ccd4b4b345` |
| Prefix | 10 | `ecdb874f1c7f74d2b5492ecbbf5f58a6ce44ce6bc64df78173aa2e07061ff2ff` |

All 40 recipes retain their original bytes, including the fingerprints
of generated programs, proofs and controls. Substituting only the old
source metadata for the generator and its one changed input reproduces
the historical catalog digests from `cf38508` and `5fa03fd`.
The 30 queue and branch audits still copy the same 3,064 bytes from
`private def dependencies` up to the comment starting `/-- Coverage follows`.
Prefix uses its own [audit](prefix/Audit.lean). These static checks
establish fixture identity only. Keep the [historical receipts](receipts.md)
with their original catalogs, support and results.

Run from the project root to reproduce the current catalogs and check
the original entry arrays and shared traversal without invoking Lean.

```sh
set -eu
unset THESEUS_PROJECT LEAN_PATH LEAN_SRC_PATH
src=verification/deterministic/stress
out=$(mktemp -d)
for group in queue branches prefix; do
  python3 -IB -W error "$src/$group/test.py"
  python3 -IB -W error "$src/$group/fixtures.py" > "$out/$group.json"
  sha256sum "$out/$group.json"
done
python3 -IB -W error - "$out" <<'PY'
from hashlib import sha256
import json, sys
from pathlib import Path
expected = {
    "queue": "0ab5281296551d41c936a4f286be2a97635015814e8b202e5161d676b002d172",
    "branches": "9b1a137b4aec5c5a9f277de6c9cd7747e9a73520413e85e889dd43c1f2598134",
    "prefix": "e0e870131fe6d31b9a71dfdb3749e8fea59ecd793438cc0cd64c7ed91d1f4456",
}
for group, digest in expected.items():
    rows = json.loads((Path(sys.argv[1]) / (group + ".json")).read_bytes())["entries"]
    payload = json.dumps(rows, sort_keys=True, indent=2, ensure_ascii=False) + "\n"
    if sha256(payload.encode()).hexdigest() != digest:
        raise SystemExit("changed recipes in " + group)
source = Path("tests/LogicDependencies.lean").read_bytes()
part = source[source.index(b"private def dependencies"):source.index(b"/-- Coverage follows")]
if sha256(part).hexdigest() != "01c94f7ea155c395097d7b145ce25068cb524ac1e893942a99444c8f64c33bfe":
    raise SystemExit("changed traversal")
PY
```
