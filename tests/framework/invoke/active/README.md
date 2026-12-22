# Offline preparation of the Combined AB invocation

Use Bash 5 on the public checkout with the ordinary pinned Lean 4.37.1
build and native importer already installed. All paths below are relative
to the checkout root except the supplied output and recipe directories.
This preparation has no dependency on Python, Git, prior trial outputs or
the historical combined installation. It does not assign trial credit.

## Inspect

```sh
r=tests/framework/invoke/active
out=/tmp/theseus-combined-sdk-new
bash "$r/combined-sdk.sh" --list
bash "$r/combined-sdk.sh" --plan "$out"
bash "$r/combined-sdk.sh" --check
bash "$r/test-combined-sdk.sh"
```

Use an unused absolute output name under an existing parent. `--list`
traverses imports and includes. `--plan` also prints shell-escaped
arguments and the Lean search path. These two modes run only shell
builtins and never create the output. `--check` additionally verifies
67 project file hashes with sha256sum. The independent shell test reads
the two previews. It rejects replacing the write flag, substituting the
old constructor proof, exposing the private helpers, and changing replay.
The recipe has only been checked in these static modes.

## Prepare when the build stage is scheduled

```sh
r=tests/framework/invoke/active
out=/tmp/theseus-combined-sdk-new
bash "$r/combined-sdk.sh" --build "$out"
(cd "$out" && sha256sum --strict --quiet -c sdk.sha256 generated.sha256)
```

Each step has a 240-second timeout. The build uses GNU core utilities,
grep and /usr/bin/time. It requires
the five installed Lean search roots from package-audit/check.py. It
sets a private search path, uses the pinned compiler directly and keeps
the Lean thread count at one. It neither builds Theseus nor runs C++.

* The 13 pair records come directly from
  `verification/deterministic/applications/costs/translations.json`.
  The pinned format is narrow. It is checked against the 12 local source
  digests, actual quoted include traversal in resolution order, and the
  link header. Each native command follows pair/generate.py and
  applications/costs/translations.py, with relative input and include
  paths, --declarations, --library or --link, and its exact Pair name.
  The importer emits each file under `pair/` with --write. Its next
  command reads the same path without that flag. Both digests must equal
  the published source pin. The resulting directory is also the optional
  --pair input to applications/costs/scope.py.
* Starting from InstallScopeCombined and ScopeCombined, the recipe
  follows only the reviewed modules and requires the complete graph.
  The two workers and AuditScopeCombined are withheld from preparation.
  `order.tsv` lists 13 native modules, 38 proof modules, and 4 dotted
  helpers. The helpers Region, PairScope, Cursor and Compose use -R .
  into `private/`. The rest use the source's immediate parent with -R
  into `objects/`. Existing Theseus imports remain installed. Direct
  engine source and object digests are recorded alongside the tools.
* All 55 modules must appear once in the single named replay, in any
  completion order. Every command has its own command, duration, status
  and diagnostic files under `logs/`. A failure leaves the attempt in
  place. The recipe checks the input, tool, engine and emitted digests
  before publishing a separate `sdk/` containing only the 51 flat
  objects. The private helper tree stays outside that directory.

## Handoff

Give only `$out/sdk` to the Combined entry of the B1 preparation map.
With the SDK after the five pinned Lake directories, use
`{"at":5,"roots":["/tmp/theseus-combined-sdk-new/sdk"]}`. For a direct
development invocation use the following command with the pinned build.

```sh
LEAN_PATH="$out/sdk" LEAN_NUM_THREADS=1 lake env lean -j1 --run "$r/One.lean" combined "$out/combined"
```

Keep the independent Erase entry separate. The supervisor must
bind the recipe and hash list externally, check the installed engine
and toolchain provenance, retain all preparation costs and failures,
and supply its independently authenticated snapshot digest for this
directory. `sdk.sha256` is a file inventory, distinct from the
supervisor's snapshot encoding.

Do not place the parent directory, the private tree or the object
staging root in any worker search path. The active launcher compiles
its own four helpers in each arm. The SDK contains provider objects
while the open command imports only the public subset. The subsequent
worker audit checks that distinction. Module bytes and search layout
alone cannot establish proof dependency or provider independence.

Review any change to the public input list and update its hashes before use.
