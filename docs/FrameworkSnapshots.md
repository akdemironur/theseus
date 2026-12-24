# Framework snapshots for the transfer trials

Each snapshot records the Lean sources, proof registrations, verifier and
measurement protocol used before selecting a new set of C++ clients.
Choose one revision below, then [check its snapshot](#reproduce-the-boundary)
in the same shell.

## First snapshot

[v1](../verification/framework-v1.json) covers 142 framework modules.
With [seed 83712503](../transfer/round1/README.md), 17 of 39 caller proofs
closed under their contract assumptions. [None linked](../transfer/round1/InitialResults.md)
to a verified implementation on the first attempt.

```bash
revision=3a784a3f98f1ce7e48f76d2b7af711e60bddc1f5
snapshot=verification/framework-v1.json
sha256=d973a599eb6d420a9b8e326759cf045e6620fca1506b3207493339dcf5e45099
```

## Second snapshot

[v2](../verification/framework-v2.json) covers 143 framework modules.
With [seed 83712509](../transfer/round2/README.md), 36 of 39 caller proofs
closed. [All ten Deposit clients](../transfer/round2/InitialResults.md)
linked automatically. The other 29 cases still had open obligations.

```bash
revision=895481000345aeb1335ec5ba53d21044225e2dcd
snapshot=verification/framework-v2.json
sha256=df797bfd66d38296c5720dfc24b31ac7affb5d8109377746b2f0ea5edecba8ab
```

## Third snapshot

[v3](../verification/framework-v3.json) covers 144 framework modules.
With [seed 83712517](../transfer/round3/README.md), [all 39 clients](../transfer/round3/InitialResults.md)
closed and linked automatically, including nine that combined PairFold
and Interlock. All three implementations required interactive proofs.

```bash
revision=ad4a4d470a7b2880a8b2dc1657da2cc4b4a5931c
snapshot=verification/framework-v3.json
sha256=514a3bfb442ff934dcedd732be72acefac11174e7c95dea5a766891b25bf851a
```

## Reproduce the boundary

The [comparison protocol](FrameworkProtocol.md) and the measured JSON
files record the original identifiers. For a fresh export of the baseline
sources, use `git archive 509b0b64bfcbb5d89ede1c4fb648d653248736f8`.
The three revisions above select the respective framework sources.
The recorded hashes below the revisions cover the JSON records.

Run from the repository root with Lean 4.37.1 and the pinned dependencies
in `.lake/packages`. The first check verifies the SHA-256 of the JSON file.
The second compares its contents with a build of the selected Git revision.

```bash
set -euo pipefail
printf '%s  %s\n' "$sha256" "$snapshot" | sha256sum -c -
snapshot="$PWD/$snapshot"
tree=$(mktemp -d)
git archive "$revision" | tar -x -C "$tree"
mkdir "$tree/.lake"
cp -a .lake/packages "$tree/.lake/"
(
  cd "$tree"
  unset THESEUS_PROJECT LEAN_PATH
  lake build Iris
  lake build theseus Theseus
  export LEAN_NUM_THREADS=1
  python3 -B tests/framework_snapshot.py
  python3 -B scripts/framework_snapshot.py --check "$snapshot"
)
```

Expect `Matched the source, proof registry, public verifier and comparison protocol`.
To replay the proofs, follow the [reproduction guide](FrameworkAcceptance.md).

## Selection and credit

The authors chose [different inputs](FrameworkProtocol.md#transfer-selection-after-the-interface-freeze)
for each round and knew the earlier examples. Each round included seven
handwritten callers and four generators with six draws and two boundary
cases each. The [evaluator](FrameworkEvaluation.md) used one Lean worker,
25 million heartbeats per command and 240 seconds per measured stage.

An open caller assumes the public laws of its dependencies. Automatic
credit required `cpp_client` to close the caller on the first attempt
and the provider proof, link, safety theorem, execution witness and
negative control to pass. Later repairs and rechecks are reported
[separately](Capabilities.md#transfer-trials).
