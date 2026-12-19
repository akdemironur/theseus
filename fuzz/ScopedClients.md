# Generated guarded workers

This [Ephyra property](scoped_clients.py) is opt-in. Build the CLI and
the shared [scoped rules](../docs/Scoped.md) first. Use a fresh temporary
directory for each independent measurement.

```sh
lake build theseus Theseus.Framework.ParallelResult Theseus.Library.Concurrent.ScheduleWorkers
export THESEUS="$PWD/.lake/build/bin/theseus"
export EPHYRA_REGRESSIONS_DIR=$(mktemp -d)
python3 fuzz/scoped_clients.py --check
EPHYRA_SEED=470127 EPHYRA_TESTS=1 python3 fuzz/scoped_clients.py --boundaries
EPHYRA_REPLAY=470127:0 EPHYRA_TESTS=0 python3 fuzz/scoped_clients.py --shrink
EPHYRA_SEED=470131 EPHYRA_TESTS=1 python3 fuzz/scoped_clients.py
```

The [typed source generator](examples/scoped_clients.rs) chooses a
saturating increment or a guarded addition of two, either with or
without a nested block on the taken branch. For each worker it picks
one outer guard or one to three inner guarded blocks. Initial values
range from 0 to 9 and 32 layouts vary the identifiers and source sites.
The generator checks 512 fixed draws against a diversity threshold and
replays five positions. Reduction preserves both scripts, branch shape,
initial value and observation set. On a replay failure it retains the
failing stage. On a passing replay it preserves the paired wrong-result
control. `--edge 0` through `--edge 3` run individual boundary cases.

Each worker borrows the same automatic object until both joins. Each
guard protects exactly one update. Release is sequenced after the return
of that call. Under all lock orders the input plus at most six updates
of at most two is within the signed domain and final byte range. The
independent oracle enumerates owner sequences preserving each worker's
order. Every step records owner and pre/post integer values. The
[native companion](scoped_runtime.cpp) checks the shared reference and
guard nesting, records values under the mutex and prints them after
both joins. Each GCC and Clang run at `-O0` and `-O2` must agree with
one allowed history as well as the final code. The successful primitive
assumption excludes failures to create a thread or acquire a mutex.
Any failed native invocation fails the measurement.

The [concurrent runner](ScopedRun.lean) runs the imported program with
both overlapping first-acquisition orders. Each response must belong to
its own outstanding call and agree with its release. For one call per
worker it also explores all worker choices and instruction alternatives
of the scheduler companion with a 96-step local bound. It requires
equality with the full set of projected release histories. Larger
scripts report fixed schedules alone. No enumeration completeness claim
extends to arbitrary thread-machine paths.

The generated caller receives only the checked ABI, translated program,
pure transition and open `Operation`. It uses `cpp_client` before the
header module has been compiled. A separate open body uses
`cpp_verify using link`. After linking, the proof checks all finite
machine paths using concurrent adequacy, the complete commit projection,
the live-state retirement cut and an exact normal result. A separate
fixed witness supplies existence. The false answer must leave one
return-site goal and is also refuted by the witness. The generated audit
checks module imports and transitive proof dependencies, including the
open caller, implementation, link, safety and exact set separately.

The printed directory contains a revision and CLI hash, compiler
versions, source hashes, generated scripts, every command with its
status and elapsed time, native histories, scheduler results, replay
positions and failures. The rejection control counts separately from
positive verification. This test never replaces a universal proof.

## Development measurements

Seed 470127 with one draw plus four boundaries yielded five audited
programs in five classes, 20 native observations and two complete
companion enumerations. Replaying draw zero alongside a new draw at
470131 gave two audited programs with eight native observations. After
integration at `bd6e144`, two fresh draws at 470149 passed with two
classes and eight native observations. Neither follow-up batch had
a complete companion enumeration. Keep the repeated program in the
replay results only. Each audit checks both the universal proof and
separate reachability. The native observations sample schedules.
