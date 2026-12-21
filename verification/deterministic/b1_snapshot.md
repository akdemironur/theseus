# B1 pre-build source inventory

Run from the committed project root with the system Python and Git installed.
The script itself must be tracked. Keep output in a separate trusted directory.
The source inventory neither selects a revision nor launches a proof,
campaign, installation or historical acceptance command.

## Object-only planning

```sh
python3 -IB verification/deterministic/b1_snapshot.py plan
```

This emits one canonical JSON line for the current Git commit. It reads
the commit tree and raw blobs using local Git plumbing. Staged edits,
working copies and ignored files are outside this view. It can describe a
commit in a development checkout containing build products. A
`git-objects` plan is insufficient for a disk check.

The `checks` field ties [matrix](matrix/plan.json) and [panel](panel/direct-v1.json)
bytes to their published policy digests. It also checks the three public
client modules in the [selection reader's order](transfer/selection.py).
The [logic version list](../../docs/LogicVersion.sha256) must include the
audit and interface roots. Every listed path must be tracked, strictly
ordered, unique and match the raw Git blob's SHA-256. The roster includes
all tracked files even when they lie outside that list.

## Check a pristine checkout

Use an isolated checkout **before** fetching dependencies or building.
Supply a new absolute path under an existing external directory. Keep the
original receipt and printed SHA-256 in the trial's immutable evidence.

```sh
python3 -IB verification/deterministic/b1_snapshot.py write "$out/b1-source.json"
python3 -IB verification/deterministic/b1_snapshot.py check "$out/b1-source.json"
```

Both steps reconstruct the Git inventory and compare the entire index and
on-disk tree. Only root `.git` administration is outside the disk scan.
Even empty extra directories, ignored `.lake`, generated objects, bytecode,
special files, hard links and symlinks fail. A normal checkout applies
no line-ending or content filters. The owner execute bit must match Git.
Non-executable entries allow no execute bits. Special permission bits fail.
Exact file permissions are included in the `prebuild-disk` receipt, so a
different umask can change that receipt while preserving the source digest.
Recheck a pristine tree with the original permissions. Do not remove local
edits or build products as part of this gate.

## Meaning and limits

Schema `theseus.b1-source/1` records the commit, tree, count and every tracked
repository-relative path with its Git mode and blob ID, byte length and raw
SHA-256. Shared blobs remain separate rows. Both modes share `sourceSha256`
over the canonical `source` object. Serialization is sorted compact JSON
with ASCII escapes and one final LF. The disk checker compares the full
canonical bytes and refuses to overwrite an existing receipt. Consumer
evidence must independently pin the intended commit, tree and receipt
digest. A matching self-generated receipt alone does not authenticate the
producer or schedule a B1 gate.

The implementation assumes trusted local Git configuration and object
store, trusted executable and script bytes, a stable checkout and exclusive
access to the output directory. Run from the checkout containing the
script. Neither the root nor the Git revision is a CLI input. The inventory
allows only regular tracked files with printable UTF-8 names, no backslashes,
at most 128 components and 4096 name bytes per path. Limits are 50,000
files, 64 MiB per file and 512 MiB summed by path. The roster includes
framework, native sources, fixtures, manifests and drivers. It does not
resolve external dependencies, certify compiled registries, establish
transfer isolation or give proof or acceptance credit. Those checks need
their own versioned evidence. The historical snapshots remain separate.

## Synthetic tests

```sh
python3 -IB -W error verification/deterministic/test_b1_snapshot.py -v
```

The tests use mocked Git responses and temporary files. They exercise
missing and duplicate roots, malformed or inconsistent blobs, source and
index drift, policy and public client changes, shadow inputs, aliasing, mode and receipt changes, and
rejection of object-only data as a disk comparison.
