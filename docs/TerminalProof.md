# A repair from C++ to a replayable theorem

## Agree on the result

Start at the [quickstart](Terminal.md). The developer supplies the following
intent for `lower_bound`. The input is a live, nondecreasing view of signed
integers. Return the least index whose value is greater than or equal to the
key, using the length if no such index exists. Leave the caller's data
unchanged and terminate normally. For example, searching `[2,7,7]` for 7
returns 1. Searching the empty list returns 0. A result between zero and the
length inclusive is insufficient.

The [C++ starter](../examples/terminal/search/search.cpp) uses an exclusive
upper endpoint. A CMake build produces the database. Theseus uses the actual
Clang entry and declaration, generates `App.program` and `App.symbol` and
suggests a three-argument layout and six private slots. The author checks
the mapping to `data`, `size` and `key`, adds sortedness to `allowed` and
supplies `objective xs key := xs.findIdx (fun x => decide (key ≤ x))`.
This independent model scans from the beginning. Review the generated
bindings before `theseus lock`. A different ownership model, length binding,
cost claim or precondition is a different task.

## What Lean checks

The accepted declaration has the following type.

```lean
theorem App.result : App.Claim App.program
```

The author's `Claim p` specializes
`Buffer.Scalar.Contract p symbol layout allowed (fun _ => 6) (fun xs k => objective xs k)`.
It quantifies over a valid view `c` and key, requires `c.xs.length ≤ 2147483647`,
pairwise order and room for six allocations before the 2³¹ block limit. The
view supplies the live integer contents, an in-range base block and runtime
memory. Lean uses mathematical integers. This proof needs no extra bound
on the key, so it includes every C++ int key. For any invocation, continuation,
operand stack and order gathering the required argument values, there is a
finite modeled path to the continuation with a fitting signed result. Every
old block, including storage beyond the slice, is preserved. Private slots
retire. Six counts allocations. Execution time is unspecified.

The public `Contract.order` law extends this to each permutation of
memory-preserving argument evaluations. `Contract.call` gives the indexed
expression rule for an owned slice at its generation, runtime memory,
base block in range and an accessible range for nonempty input. It returns
the same slice, a normal value and no events. The theorem starts from a
modeled invocation. It assumes the selected frontend correspondence,
valid caller resources and the pinned framework. It does not prove the
native binary correct, supply an arbitrary caller's argument proof or
establish a claim about concurrent mutation.

## One failed step and a saved proof

The quickstart uses `cpp_readonly_plan selected` to show a candidate, then
`cpp_readonly_prove selected` to elaborate it. The checked `correct` theorem
depends on the selected declaration, layout, exact objective and available
laws. Inspect `theseus goals --json`. At the last `cpp_inspect` the local goal
is `Claim program`. A typical progression from the same root is

| Request in `theseus session` | Result | Decision |
|---|---|---|
| `{"op":"try","tactic":"assumption"}` | `failed_attempt` | No local assumption has the whole contract. Read `failure` and the unchanged root. |
| `{"op":"try","tactic":"intro c"}` | `open` | Inspect the introduced `View`. A universal claim still needs a proof. |
| `{"op":"suggest","laws":["correct"]}` | `suggestions` | Check `accepted` and the list of premises for `apply correct`. |
| `{"op":"try","tactic":"exact correct"}` | `checked` | `trial.proof.constants` contains `App.correct`. Copy this reply's `fork`. |
| `{"op":"commit","from":"FORK"}` | `checked` with `edit` equal to `committed` | Review `Proof.lean`, close the session, run `theseus verify`. |

The accepted edit is ordinary Lean.

```lean
theorem result : Claim program := by
  cpp_inspect
    | cpp_replay_at [] => cpp_meter exact correct
```

Only the last step is needed. The author can replace both lines after `by`
with `exact correct`. The meter records work, and the checkpoint allows a
later author to inspect or replace this step. The SDK also contains an
[automatic proof](../examples/terminal/search/automatic/Proof.lean) and
a [full manual proof](../examples/terminal/search/manual/Proof.lean).

## Inspect the loop itself

From the same application, while the C++ file is still original, create
a second target for the manual proof. This leaves `search` untouched.

```sh
sdk=$(dirname "$(dirname "$(command -v theseus)")")
theseus inspect --function 'lower_bound(int const*, int, int)' --target manual
theseus generate
cp "$sdk/examples/terminal/search/manual/"{Spec,Proof}.lean verification/manual/
theseus lock
theseus goals --json
theseus session
```

Send `{"op":"state"}`. This complete proof has three recorded checkpoints.
Use the corresponding `goals[].id` values at `point.line` 7, 8 and 10 for
READ, YES and NO. Copy IDs from the same disk root. The following queries
are independent.

```jsonl
{"op":"inspect","line":7,"position":"before"}
{"op":"ask","goal":"READ","question":"w.lo ≤ m ∧ m < w.hi"}
{"op":"ask","goal":"READ","question":"c.xs[m] < key"}
{"op":"ask","goal":"YES","question":"m < answer key c.xs"}
{"op":"ask","goal":"NO","question":"m < answer key c.xs"}
{"op":"close"}
```

The statuses are `context`, `proved`, `unknown`, `proved`, `refuted` and
`closed`. A successful question adds a kernel-checked local `cpp_fact`.
Use `{"op":"state","from":"FORK","compact":false}` to see its new binding.
The proof state before the conditional admits either outcome. Sorted
singleton inputs `[1]` and `[3]` with key 2 go opposite ways at index zero.
The file's `nonempty` and `directions` check the domains and comparisons.
The `@7 before` marker is an author's source association with an inductive
state. It makes no assertion about a concrete program counter.

Write `a` for the first qualifying index. The manual proof maintains
`lo ≤ a ≤ hi ≤ length` and ranks the loop by `hi - lo`. Initialization
uses `List.findIdx_le_length`. The guard gives `lo < hi`. Lemma `half`
relates signed truncating division of the nonnegative difference to
natural division. Thus `m = lo + (hi-lo)/2` is inside the window and the
read is in bounds. Lemma `partition` uses sortedness to show that if the
middle value is small, all earlier values are small too. Conversely
`m < a` means the predicate failed at `m`. Increasing `lo` to `m+1` or
reducing `hi` to `m` preserves the bounds and strictly decreases the rank.
At exit the endpoints coincide with `a`. The positive branch fact would
be false in its sibling.

Run `theseus replay --target manual` outside the session. The more general
problem of a bad invariant versus a source bug has a [checked singleton
example](Playback.md). Pure bounds admit `lo = hi = 1` on `[7]` with key 7,
although the actual unmodified search returns 0.

## Repair a preserving edit and reject a bad one

Continue in the disposable application. Return to the quickstart target
explicitly. The first two stale results are expected.

```sh
sed -i 's/while (lo < hi)/while (hi > lo)/' search.cpp
cmake --build build
theseus replay --target search
theseus generate --target search
theseus generate --target search --apply
theseus check --changed --target search --json
theseus lock --target search
theseus lock --target search --update-source
theseus verify --target search
theseus replay --target search
```

Review the proposed import and the lock diff before both explicit updates.
The old lock remains stale until the source update. The generated program
changes and the dependent spec and proof are checked again. The same author
files prove the unchanged property. `verify` and `replay` independently
report `verified` for the new translation.

Now make equality take the wrong branch.

```sh
sed -i 's/data\[mid\] < key/data[mid] <= key/' search.cpp
cmake --build build
theseus generate --target search
theseus generate --target search --apply
theseus lock --target search --update-source
theseus verify --target search --json
```

The plan cannot prove the required partition. The diagnostic mentions
`the result predicate must partition the observed comparison at the read index`.
Keep the original objective. A failed partition proof by itself is
inconclusive. The [playback experiment](Playback.md) independently
establishes the offending invocation with a singleton and equality.
Restore just the project source from the starter and replay again.

```sh
cp "$sdk/examples/terminal/search/search.cpp" .
cmake --build build
theseus generate --target search --apply
theseus lock --target search --update-source
theseus replay --target search --json
```

For a second loop use five slots, require only the signed
length bound and specify `xs.count key`. The [count specification](../examples/terminal/search/count/Spec.lean)
checks empty input and repeats. To run that supplied exercise use

```sh
theseus inspect --function 'count_equal(int const*, int, int)' --target count
theseus generate
cp "$sdk/examples/terminal/search/count/"{Spec,Proof}.lean verification/count/
theseus lock
theseus verify
theseus replay
```
