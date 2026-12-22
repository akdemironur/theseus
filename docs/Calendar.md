# Two upstream methods, from the build to the theorem

The first target is Boost.Date_Time 1.90.0. The source question is whether
the Gregorian operation recognizes exactly the years in which the cumulative
count gains a day. The second is the const observer of the pinned ring-span-lite
specialization. Both are calls through the original member declarations.

## Inputs and reproduction

Use a [terminal installation](Terminal.md), Clang 22, Ninja, CMake and a local
copy of Ubuntu's `libboost1.90-dev_1.90.0-6ubuntu1_amd64.deb`. Set `SDK` to the
installation prefix, `DEB` to that file and `RING` to the absolute path of the
pinned `third_party/ring-span-lite` distribution, including its SHA256SUMS.
The upstream headers stay external. Respect the Boost Software License 1.0
and the distribution's LICENSE.txt. No download or source patch is required.

Run the whole exercise, including negative controls, with

```sh
export PATH="$SDK/bin:$PATH"
bash "$SDK/examples/terminal/calendar/check.sh" "$DEB" "$RING"
```

The script prints the temporary project root and leaves the sources, build
databases, proof modules, receipts and JSON reports there. Here are the steps
to run only the two Boost positives in a new working directory.

```sh
export PATH="$SDK/bin:$PATH"
example="$SDK/examples/terminal/calendar"
printf '%s  %s\n' 7b89698c907fd5d33ccd439674fa53803139923822181c87b910579827aca379 "$DEB" | sha256sum -c -
work=$(mktemp -d)
dpkg-deb -x "$DEB" "$work/boost"
mkdir "$work/calendar"
cd "$work/calendar"
cp "$example"/{selector.cpp,CMakeLists.txt} .
cmake -S . -B ../build -G Ninja -DCMAKE_CXX_COMPILER=clang++-22 -DBOOST_INCLUDE="$work/boost/usr/include"
cmake --build ../build
theseus init --compile-commands ../build/compile_commands.json
theseus inspect --target calendar --function 'boost::date_time::gregorian_calendar_base<Parts, int>::is_leap_year(int)' --json
theseus generate --target calendar
cp "$example"/{Spec,Provider,Proof}.lean verification/calendar/
theseus lock --target calendar
theseus verify --target calendar --json
theseus inspect --target client --function 'client(int)'
theseus generate --target client
cp "$example"/caller/*.lean "$example/Provider.lean" verification/client/
theseus lock --target client
theseus verify --target client --json
theseus replay --target calendar
```

The static member comes from `gregorian_calendar.ipp:169`, with the return at
line 172. Inspect `verification/calendar/source.json` for the entry, dependency
digests and source occurrences. The generated `Imported.lean` represents
`App.program` and the selected `App.symbol`. On the measured machine this was
Clang 22.1.2, x86-64, C++20, `selector.cpp` entry 0 with a single include
root pointing at the extracted package. There is no receiver parameter.
The aliases for year, month and day are all int. The selector also checks
`BOOST_VERSION` at compile time.

| Input | SHA-256 |
| --- | --- |
| boost/date_time/gregorian_calendar.hpp | `6998419f0e5b997375430461524f90ccd9d88463173df4fe8a585ada3341db17` |
| boost/date_time/gregorian_calendar.ipp | `1ea9caa85322c817b7460143ce1c815cbd5fae994d8b65e5db4a38a22d405fb3` |
| nonstd/ring_span.hpp | `9cdd8ffbfdaf35efe0050f53667370bee49082dc445118a76198d492a68ac9a3` |

The earlier linked-header route encountered `cstdlib` before reaching this
body. The projection uses Clang's actual instantiation and the executable
declarations needed by the selected function. The dependency receipt includes
preprocessing inputs even for omitted bodies. Clang, projection and translation
are trusted for correspondence to C++. Lean checks the resulting machine
theorem. Compilation and binary equivalence remain outside this result.

## What the author proved

`Spec.lean` gives the independent property, using unbounded mathematical
division by positive constants.

```lean
def D (y : Int) : Int := y / 4 - y / 100 + y / 400
def leap (y : Int) : Bool := decide (D y - D (y - 1) = 1)
```

`App.result : App.Claim App.program` unfolds to
`Unary.Contract program symbol allowed (fun y => boolean (leap y)) 1`.
The argument is already evaluated, fits signed int32 and satisfies
`1 ≤ y ∧ y ≤ 2147483647`. Runtime memory has no active constant evaluation,
contains the reserved index zero and has space for one slot below the
2³¹-block limit. There is no heap input or caller ownership transfer.
For every call-site Info, continuation and stack tail, the invocation with
argument order `[0]` runs a finite silent segment under `Policy.all`. It
returns the indicated Boolean on the stack, restores the caller's scopes
and every earlier block, and retires the one private parameter slot. This
normal return rules out a fault or escaping exception in the segment.
The contract does not cover evaluating an arbitrary argument expression.

The author-owned `Provider.lean` checks lookup and the entire selected body
via `Unary.implement`. The quotient must fit even for a remainder. Positive
years let the proof turn C++ truncating remainder into mathematical modulo.
`Eval.binary` covers both permitted operand orders. The casts load the actual
parameter and convert nonzero remainders to true. The two `choose` rules
show which right operands execute under short circuiting. Divisibility by
100 implies divisibility by 4, and divisibility by 400 implies divisibility
by 100. Those facts let Lean prove the independent difference formula.
`App.illustrate` instantiates the call in fresh memory at 1900 (false) and
2000 (true). There is no finite-sampling step in the universal proof.
The proof adapts arithmetic and expression lemmas from the earlier development
demo. The actual static-member, arbitrary caller frame and independent client
checks were added here. This is a development result, excluded from fresh
author measurements.

The client is checked first in `Client.lean` with a typed hypothesis about
the callee selected by the imported call. Its result is conditional.
`Proof.lean` discharges the hypothesis with `Provider.lean` over that same
client translation. The outer call and inner call together retire two slots.
The CLI audits and independently replays all units, with only `propext`,
`Classical.choice` and `Quot.sound` allowed.

## A changed divisor

In a disposable extraction the script changes `year % 400` to `year % 401`.
Both old targets become stale. Refreshing the member while keeping the law
fixed yields a literal mismatch at `gregorian_calendar.ipp:172:57` in
`Eval.lit`. The old proof supplies 400, the new import needs 401.
A failed proof alone would leave the outcome open. Under a separate lock the
`changed` target proves **the negation** of the original provider law.
A fixed permitted execution at 2000 returns zero. The original law entails
one for every allowed execution. `Playback.returns` makes the contradiction
explicit. The script restores the original source bytes and the original
lock replays. The application never edits the generated Lean program.

## A second header

```sh
(cd "$RING" && sha256sum -c SHA256SUMS)
example="$SDK/examples/terminal/ring"
work=$(mktemp -d)
cd "$work"
cp "$example"/{selector.cpp,CMakeLists.txt} .
cmake -S . -B build -G Ninja -DCMAKE_CXX_COMPILER=clang++-22 -DRING_INCLUDE="$RING/include"
cmake --build build
theseus init
theseus inspect --target ring --function 'nonstd::ring_span_lite::ring_span<int, nonstd::ring_span_lite::default_popper<int>, false>::empty()'
theseus generate
cp "$example"/{Spec,Proof}.lean verification/ring/
theseus lock
theseus verify --json
```

Here the method has a receiver. The claim checks the current record layout
(size 32, alignment 8, field offsets 0, 8, 16, 24, 0) and invokes the actual
`empty() const` at line 563. For any live runtime receiver of the named class
with a live unsigned-long count field holding `n`, the call returns `n = 0`.
The observer requires an ordinary continuation, a gathered receiver argument
and room for the one receiver slot. It crosses the noexcept barrier and
leaves exactly the original memory plus a retired slot. `App.exampleInput`
witnesses the projected receiver and field assumptions. It does not prove
construction or reachability from a complete ring client. The proof reuses
the public observer rule and checks the actual expression, load and field
mapping against this selection.

## Reproduction results

One installed development build completed the script above in 139.29 seconds,
including preparation and negative controls. Independent kernel replay took
2,318 ms for the member, 2,783 ms for the client, 1,834 ms for the refutation,
2,330 ms for the restored member and 1,824 ms for the ring observer.
Both obsolete requests returned `stale`. The original proof against the
refreshed mutation returned `lean_error`. The source checkout records
the binary, translation and lock digests alongside these observations in
`verification/terminal/upstream-playback.json`. These are scripted checks
of known solutions. Author time is unmeasured.
