# Select a function from a CMake build

Build the SDK in the Theseus checkout. Elan must have the version from `lean-toolchain`. Use Clang 22 on `PATH` as `clang++-22` or `clang++`, CMake 3.20 or later, Ninja, Python 3.10 or later, GNU `sha256sum`, `timeout` and `diff`. The commands below use `clang++-22`. Substitute the absolute path of your Clang 22 driver if needed. The tested C++ configuration uses C++20 and the x86-64 Linux target. Check the compiler reported by `doctor`.

```sh
lake build
work=$(mktemp -d)
sdk="$work/sdk"
.lake/build/bin/theseus install "$sdk"
export PATH="$sdk/bin:$PATH"
theseus doctor
```

To include additional lemmas about the same model, run `lake build Theseus.ModelLaws` before installing into a new directory with `--with-model-laws`. The default installation contains the proof rules used by the examples.

## Select the build and overload

Run from the application root. This block uses the installed search project. For your own project, keep its configured build flags and generated headers. Enable the compilation database, rebuild and substitute the actual translation unit and signature.

```sh
cp -R "$sdk/examples/terminal/search" "$work/app"
cd "$work/app"
cmake -S . -B build -G Ninja -DCMAKE_CXX_COMPILER=clang++-22 \
  -DCMAKE_EXPORT_COMPILE_COMMANDS=ON
cmake --build build
theseus start --target search --tu search.cpp \
  --function 'lower_bound(const int *, int, int)'
```

The target names a verification directory. Use `--preview --json` on the start command to inspect a selection before registering it. Use `--compile-commands PATH` for an external build and `--entry INDEX` to resolve ambiguity. Check the [database receipt](CompilationDatabase.md), [overload and reachable definitions](Selection.md), return type and selected body. The example begins with an intentionally impossible draft. The two optional starting points `--contract lower-bound` and `--contract count-equal` write complete example contracts and candidate proofs for matching shapes. Read them just as carefully.

## State and approve the requirement

```sh
case_dir=verification/search
cp "$sdk/examples/pilots/lower_bound/Spec.lean" "$case_dir/"
cat "$case_dir/Spec.lean"
```

Inspect `Imported.lean` and `source.json` alongside the spec. State the preconditions, answer, permitted writes, alias rules and lifetime effects in ordinary Lean. Include `tasks.json` before locking if the proof will use [tasks](Tasks.md). The reviewer runs

```sh
theseus lock --target search --json
```

Record the returned `lock` outside the worker's writable tree after checking the statement, selection, build and `semantic` boundary. Set `REVIEWED_LOCK` to that approved digest. Check it before handing off the proof.

```sh
theseus review --target search --expect-lock "$REVIEWED_LOCK"
```

The review reconstructs the statement without loading a proof. It cannot judge whether the statement captures your intent. Protect the reviewed inputs and digest with normal repository permissions. The CLI does not assign roles.

## Check the proof

```sh
cp "$sdk/examples/pilots/lower_bound/SearchLoop.lean" "$sdk/examples/pilots/lower_bound/Proof.lean" "$case_dir/"
theseus check --changed --target search
theseus trust --target search --expect-lock "$REVIEWED_LOCK"
```

For your own function, follow the [proof guide](TerminalProof.md). Only a fresh successful trust check against the approved digest establishes this [semantic result](Trust.md). Use the [JSON reference](TerminalAPI.md) for automation and recovery.

For CTest, add the following to the project before configuring the reviewed build. Supply `-DCMAKE_PREFIX_PATH="$sdk"` and `-DREVIEWED_LOCK="$REVIEWED_LOCK"` at configuration time. Recheck any resulting changes to the database.

```cmake
enable_testing()
find_package(Theseus CONFIG REQUIRED)
if(DEFINED REVIEWED_LOCK)
  theseus_verify_target(search LOCK "${REVIEWED_LOCK}")
endif()
```

Run `ctest --test-dir build -L '^theseus$' --no-tests=error --output-on-failure`. A changed source or wrong digest fails this test.
