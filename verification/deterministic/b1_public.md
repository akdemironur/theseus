# Checking supplemental public proofs

[The reader](b1_public.py) binds selected internal proof jobs in phases
1 through 11 to separate, serial B1 jobs. Each proof root keeps its own
local objects, raw logs, translation checks and named and per-root replay.
A reference from another phase creates no additional observation. The
[selector](development/phases.md) also contains standalone commands with
other outputs. The reader rejects those names. One read-only CLI check
of the partial list header is inserted before its users, including
indirect imports.

## Supervisor interface

Use `python3 -IB` from the project root. The supervisor supplies the
authenticated source dictionary `src` from the [snapshot](b1_snapshot.md),
a new external absolute directory `root` and an independently reviewed,
ordered list of names. For example, to obtain the records for three jobs
from an existing supervisor module in this directory, use

```python
import b1_public
names = ["joint", "agreement", "bookkeeping"]
specs = b1_public.specs(src, names)
bundle = b1_public.proposal(root, src, specs)
```

Append `gates` in order to the [scope and review](b1_coverage.md),
`requires` to the review edges and each `jobs` entry to a distinct
driver stage in order after registry verification. Each job holds a
single `new/public-` key. The policy covers the selected graph and
source hashes, including the adapters and registered direct imports.
The [direct controller](b1_direct.md) supervises one such job.
Use the exact job environment and argv. In the output directory capture
the outer streams in `stdout` and `stderr`. Keep the proof driver's own
directory at `trial`. The readback has no trial directory.

Seal `receipt.json` from supervisor observations with these fields.

* `schema` is `theseus.b1-public/1`, `review` the external review digest,
  `command` the reviewed job digest and `cwd` the absolute project root.
* `before` maps `registry` to its verified digest. For jobs that use the
  partial list it also maps `new/public-3-partial-source` to the readback
  digest. Both checks precede consuming proofs.
* `startNs` and `endNs` use the supervisor's monotonic clock. The inner
  journal uses a different clock. The sum of sequential child times must
  fit the outer interval.
* `exit` is integer zero. `stdout` and `stderr` are raw SHA-256 digests.
  For proof jobs only, `manifest` and `index` are digests of the two
  corresponding JSON files in `trial`.

Call `b1_public.check(release, snapshot, plan, review, pin, root, names,
observations, system, registry_pin)`. Supply the review pin, the exact
key-to-receipt digest map, an independently captured `replay.toolchain()`
under the approved build environment and the trusted registry digest.
Keep these outside the submitted output. This reopens registry evidence,
checks its reviewed argv and matches tools and project inputs. It uses
the journal in read-only mode under the trial lock, reconstructs the raw
results and compares the entire index and outer response. Only one initial
attempt with a successful close qualifies. The reader has no proof
launcher. The trusted supervisor still owns isolation and capture. No
matrix slot, performance, body or acceptance credit follows.

## Static and synthetic checks

```sh
python3 -IB -W error verification/deterministic/test_b1_public.py -v
```

Thirteen tests passed. The actual public import graph gave 61 eligible
roots and 1,971 child stages, plus one header readback shared by nine
roots. That test uses synthetic revision identifiers and builds no proofs.
The two-root synthetic journal checks re-hashed missing replay lines,
stale translation, missing evidence, null results, wrong tools, extra
fields, invalid resource counters, status-only output, impossible outer
duration, missing prerequisites and mismatched registry verification.
The tests forbid subprocess launches. A supervisor and real observations
are still needed for an execution verdict.
