# Direct integer effects and framed clients

This is an opt-in development campaign for the
[direct-call rules](../Theseus/Framework/Effect.lean). It has no scheduled
run. Keep these examples separate from the frozen comparison and later
transfer programs.

## Inputs and observations

The [Ephyra stream](examples/effect_clients.rs) generates five fields.

* Choose pre-increment, pre-decrement, assignment of the old value plus
  three or assignment of the old value minus two. Let d be the signed
  change. The header returns the new integer.
* Choose one to four calls. Each call updates the same live local and
  initializes a new, distinct result object.
* Vary the order of two declarations and the two subtraction expressions
  in the final sum independently. The updated cell and untouched local
  always start with **equal values and different addresses**.
* Start with zero, −17, seven or near either signed 32-bit limit. Stop at
  the limit when progressing towards it. The lowest initial literal is
  −2147483647. The final operation can produce −2147483648.
* Choose names, row offsets and indentation with a style index from 0 to 31.

The [driver](effect_clients.py) simulates separate cells by position and
checks every update and the retained value after each call. Its native
preflight bounds the differences to ±48, their sum to ±96 and the final
exit code to 32 through 224, including the longer stress cases. All
mutations are in separate full expressions. The final expression only
reads initialized objects. No operand evaluation order can change the
observation. The oracle expects the singleton set containing 128 plus the
difference between the updated cell and the retained one, plus the
difference between the final result and that same retained cell.

The open caller states the corresponding mathematical claim
`128 + 2 * d * count` and takes a public `RefEffect`. It does not import
the header, implementation or witness proof. It is elaborated before the
open body. The body imports the header translation and quantifies over any
linked executable and any input for which n and n + d fit. Both files
contain a single theorem. The common invocations are `cpp_client` and
`cpp_verify using link`. The link uses the exact-write proof to establish
the supplied abstract contract.

Every source pair must pass stale-file rejection and native import
freshness, the fixed interpreter, complete exploration with fuel 2,000
and 500,000 nodes, and GCC and Clang at both `-O0` and `-O2` in C++20
mode. The independent Lean witness supplies only reachability. The link
and witness together prove the exact outcome set. The audit examines
transitive type and proof dependencies, import barriers, all generated
helpers, framing, repeated calls when present, source links and axioms.

There are two different controls. A synthetic contract grants a budget
for one fewer update by excluding the last input and all values beyond
it in that direction. It must leave one unresolved inequality at the
last call. An independent reachable result refutes the claim obtained by
dropping one of the differences from the observation. A timeout, stale
file or missing premise cannot count as this refutation.

## Running and replaying

Start in a built checkout. Keep the tested CLI pinned in `THESEUS` during
overlapping work. The driver copies it into a new directory, prints the
path, and records the planned inputs, code and tool versions before
running the cases. Each case retains Lean modules, translations, per-stage
logs, file digests, wall times and artifact sizes. The limits are one Lean
worker, 25 million heartbeats per command and 240 seconds per stage.

```sh
lake build theseus Theseus.Framework.Client Theseus.Library.Execution
export CXX=g++ CLANGXX=clang++-22
python3 fuzz/effect_clients.py --check
EPHYRA_SEED=549212 EPHYRA_TESTS=1 python3 fuzz/effect_clients.py --boundaries
EPHYRA_REPLAY=549211:0 EPHYRA_TESTS=0 python3 fuzz/effect_clients.py --shrink
python3 fuzz/effect_clients.py --stress
```

Use `--edge 0` through `--edge 3` for individual boundary cases. The
shrinker retains the update, local and read order, endpoint class and
single-call versus multiple-call distinction. It reruns the complete
positive proof, synthetic failure, witness and audits on each accepted
candidate. The `--stress` sequence varies only the number of calls.

## Development observations

Seed 549211 produced 497 distinct source pairs in 512 generator checks,
with 125 distinct combinations of update syntax, call count, declaration
and observation order, and unary minus on the initial literal. These are
source variations within one straight-line family. The generator check
also replays the zero-based indices 0, 1, 2, 3 and 511 and verifies all
positive invocation surfaces. It checks the SHA-256 digest
`39d2985eb08ecef71bd3b4a885d2ce8b9356e098a1f4acad92183c25e4576922`
of the first four tuples, boundary and stress tuples, source pairs,
oracle predictions, body and caller texts in sorted-key JSON order.

An initial development run used draws 0 and 1 at that seed and the four
boundaries. All six passed. The initial control denied just the final input.
The published control uses a one-sided bound, admitting all preceding
updates and denying the last one. A separate witness diagnostic took
115.03 s for a two-call `rfl` proof. The same existence check took 0.80 s
with `Library.Execution.witness` and `decide +kernel`. The first diagnostic
was stopped after that completed case. These timings include Lean startup.

With the published control, draw 0 at seed 549212 and four boundaries
passed all five body, open caller, link and audit checks, with five fixed
and complete observations and 20 native runs. Their results in order were
134, 130, 124, 146 and 112. Replaying `549211:0` yielded 120. Reducing
the tuple (3, 2, 1, 2, 21) to (3, 2, 1, 2, 0) kept the same outcome and
the same unsatisfied bound at the last call, moving from `case.cpp:8:21`
to `case.cpp:6:15`. Both replay and reduction passed the positive checks.
Both also refuted the incomplete observation using a real execution.

### Reproduction and scaling on the direct-contract revision

After a session interruption, the archived run on the engine at
`0f950da` repeated the reduction above, checked the five stress points
and used `EPHYRA_SEED=549223 EPHYRA_TESTS=3` with `--boundaries`.
The seven distinct pairs and seven shapes passed, including 28 native
observations. The new draws returned 124, 112 and 124.

The following development measurements include startup and cached
imports with one Lean worker. Each point built its own fresh caller.
Other processes were running. Use these single samples to inspect growth,
independently of the matched serial comparison.

| Calls | Caller seconds | Caller olean bytes | Audit seconds | Whole case seconds |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 1.515 | 71,864 | 5.789 | 13.179 |
| 2 | 1.033 | 83,008 | 5.638 | 12.597 |
| 4 | 1.211 | 105,080 | 5.660 | 12.905 |
| 8 | 1.553 | 148,912 | 5.639 | 13.937 |
| 16 | 2.357 | 236,656 | 5.654 | 15.730 |

All five stress pairs passed. Peak child RSS across those cases was
1,810,088 KiB. The artifact grew by about 11 KiB per additional call.
The audit took longer than the caller even at sixteen calls. Each audit
rechecks the dependency closure in a separate process. No timing in this
table isolates the kernel from elaboration.
