# Diagnose a terminal result

Use `theseus doctor --json`, then run the failing project command with
`--json`. Look at `status` first. The relevant fields may include `message`,
`choices`, `chain`, `module`, `diagnostics`, `goals` or `diff`. An open proof
does not establish a C++ failure. The [API](TerminalAPI.md) describes the
scope of each status. The [worked repair](TerminalProof.md) starts at a
CMake build and ends at an independent replay.

## Setup and selection

| Symptom | Small reproduction and recovery |
|---|---|
| `missing_input` | Run `theseus inspect` in an empty directory. Configure and build with [CMake](CompilationDatabase.md), then run `theseus init`. If `doctor` names a missing module or Lean pin, provision that exact local installation first. |
| `invalid_input` | A database containing `{}` has no row array. Regenerate the database. A malformed session line such as `{` gets this complete response, `{"message":"Expected a JSON request","schema":"theseus.project/v1","status":"invalid_input"}`. Send a valid request next. |
| `ambiguous` | Put databases in both the application root and `build`, or use two commands for one source. Read `choices` and repeat `init --compile-commands PATH --entry INDEX`. For `inspect --function choose`, use the qualified signature from [the overload example](Selection.md). |
| `unsupported_option` | A row using `@args.rsp`, a compiler wrapper or a missing C++20 mode is outside the [supported profile](CompilationDatabase.md). Select a supported actual build. Do not strip flags from the record. |
| `import_failure` | A missing forced include or generated header prevents even dependency collection. Read Clang's path and run `cmake --build BUILD_DIR` or reconfigure. The [two-configuration fixture](Selection.md) distinguishes missing files from changed macros. |
| `unsupported` | A function requiring a `switch` through a direct helper fails with the use-site `chain`. [Change only the call](Selection.md) from `sample::choose` to `sample::via` to see the boundary. A template with no concrete instance needs a real compiled caller. |
| Selection finds no definition | A mere declaration `int f(int);` is insufficient. Use a translation unit including the definition. Check system versus user include roots. The new route follows one translation unit. |

## Proof and session

| Symptom | Next step |
|---|---|
| `draft` | Try `lock` immediately after `generate`. Replace the proposed domain and result with the agreed intent, confirm effects and bounds and remove the draft comments. A generic `False` placeholder needs a real call contract. |
| `open` | Inspect `goals` and Lean error text. For a file without recorded goals, add `cpp_inspect` on a line of its own before the failing step in `Proof.lean`. Check prerequisite modules first. |
| `missing_goal` | `theseus explain missing` has no current match. Fetch a new `state` or `goals`. Distinguish the Lean path within a checkpoint from the structural Clang path in `occurrences`. |
| `failed_attempt` | At the open search claim, try `assumption`. Review `failure`, the selected `trial.before` and `unchanged.goals`. The latest disk root still contains every sibling. Try another rule independently. |
| `lean_error` | Compare expected and actual types at the first error, e.g. a suffix of sevens at a store of six in [Stamp](Tasks.md). A parse error and an inapplicable generated lemma can both appear here. |
| `App.Claim ignores the program argument` or `Bind the contract to App.symbol` | Try `def App.Claim (_p : Theseus.Program) := True` or replace `True` with `_p = _p` in a disposable spec importing `Imported`. Restore a contract about the selected call on the supplied program. Check the domain, observable behavior and frame before locking. |
| `unsupported_automation` | Read the proposed loop and the planner's reason. Remove the plan and prove commands and write ordinary Lean. See the [manual alternative](TerminalProof.md). A ternary result or loop outside a supported search or fold can need direct rules. |
| `unknown` | Ask whether `c.xs[m] < key` before the conditional. Both outcomes are feasible. Check the proposition spelling and query each branch. A general absence of evidence says nothing about feasibility. |
| `budget_exhausted` | Check the heartbeat or recursion diagnostic and the last completed module. Isolate one step and run `profile`. The session may need `reload`. Do not raise a proof budget to resolve a false obligation. |
| `interrupted` | During an active worker request run `theseus cancel` from the project in another terminal. Send `{"op":"reload"}`. If launch itself failed, start `theseus session` again. No speculative edit is saved. |
| `stale` | Edit `search.cpp` after generation, or save a changed proof before accepting an old fork. For C++ review `generate`, use `generate --apply`, compare `lock` and, for source-only changes, `lock --update-source`. For a changed build repeat `init` and selection first. A changed generated module requires moving both generated files aside. For a changed proof use a new state. |
| `rejected` | A proof of `True` in place of `App.result : App.Claim App.program`, a hidden axiom, or an incompatible task response fails acceptance. Inspect `diagnostics` or `log`. Restore the exact statement and supply the missing proof. |
| `missing`, `conditional` or `blocked` | Run `theseus task graph --json`. The [client exercise](Tasks.md) has open Provider, Store and Representation tasks. Complete the missing predecessors and compose. Missing work cannot certify the parent. |

## A bad bound at a write

The [restock example](../examples/terminal/restock/) owns a mutable slice.
The routine decrements its remaining length, then stores 4 in that cell.
Each earlier block outside the permitted footprint must survive. The
author's [contract](../examples/terminal/restock/Spec.lean) requires a list
of exactly the original length, filled with 4, and two private slots.
Review the generated draft before replacing it with the example files.

```sh
sdk=$(dirname "$(dirname "$(command -v theseus)")")
example="$sdk/examples/terminal/restock"
app=$(mktemp -d)
cp "$example"/{CMakeLists.txt,restock.cpp} "$app/"
cd "$app"
cmake -S . -B build -G Ninja -DCMAKE_CXX_COMPILER=clang++-22
cmake --build build
theseus init
theseus inspect --function 'restock(int*, int)' --target restock
theseus generate
v=verification/restock
cp "$example"/{Spec,Proof}.lean "$v/"
theseus lock
theseus goals --json
```

At `restock.cpp:4:5` the first checkpoint has an index bound and a required
preservation sibling. The later checkpoint shows the `List.set` update to
the suffix as the footprint obligation. Weaken just the invariant and pause
once the index goal has been simplified.

```sh
sed -e 's/valid k := k ≤ xs.length/valid k := k ≤ 2147483647/' \
    -e 's/· simp \[pending, contents\]/· simp [pending, contents] <;> omega/' \
    -e 's/rw \[size\]; omega/rw [size]; simp/' \
    -e '/    cpp_vc_next/,$d' "$example/Proof.lean" > "$v/Proof.lean"
printf '    cpp_inspect -- @4 before\n\nend App\n' >> "$v/Proof.lean"
theseus check --changed
theseus session
```

Use the ID for `k < xs.length` as G.

```jsonl
{"op":"inspect","line":4,"position":"before"}
{"op":"why","goal":"G"}
{"op":"try","goal":"G","tactic":"omega"}
{"op":"suggest","goal":"G"}
{"op":"close"}
```

The prior count is `k+1`. It fits, the index `k` is natural, and the updated
slice has the original length. The proof still lacks `k < xs.length`.
`omega` fails and the sibling for preservation remains open. A candidate
invariant is that the count never exceeds the **original length**. Restore
the full script and check initialization, both body obligations, the
decreasing count and exit together.

```sh
cp "$example/Proof.lean" "$v/"
theseus check --changed
theseus verify
```

For a different failure, replace a required owner by a loan at
[the delete expression](Selection.md). Repair the ownership argument with
the public reclaim law. A missing proof permission by itself does not
establish an invalid native pointer. To reject an actual change to behavior
see the [singleton playback](Playback.md).
