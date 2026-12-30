# Use the existing Clang build

Run the [terminal workflow](Terminal.md) in the application root. Use a
real working build configured for Clang 22 and C++20. When setting up a
new CMake tree, request the database and build any generated dependencies
before inspecting declarations.

```sh
cmake -S . -B build -G Ninja -DCMAKE_CXX_COMPILER=clang++-22 -DCMAKE_CXX_STANDARD=20 -DCMAKE_EXPORT_COMPILE_COMMANDS=ON
cmake --build build
theseus init --json
theseus inspect --json
```

Automatic discovery checks `compile_commands.json` and
`build/compile_commands.json`. A missing file gives `missing_input`. Two
databases give `ambiguous`. Supply `--compile-commands PATH` to resolve
that case or to use a separate tree. There is no fallback to guessed flags.

## Select a translation unit and configuration

`init` returns `initialized` and an `entry`. If more than one row fits,
inspect the `choices` returned with `ambiguous`. Indices are zero-based.
`--tu FILE` filters by the source path relative to the application root.
Use `--entry INDEX` for the particular command when a file is built more
than once. For a header, select the translation unit that includes it.
The [configuration example](Selection.md) builds the same source twice
with different macro values and a generated header. For that example,
the first decision may look like this.

```sh
theseus init --compile-commands build/compile_commands.json --tu 'selected value.cpp' --json
# Read choices and locate the row containing -DCHOICE=7. Here its index is 0.
theseus init --compile-commands build/compile_commands.json --entry 0 --json
theseus inspect --function 'configured(int)' --target chosen --json
```

The output contains the database filename, original working directory,
source, full argument list, compiler, effective flags, input spelling,
entry index and identity. The project remembers the selected row in
`.theseus/project.json`. Avoid placing secrets in build flags since these
records include definitions and absolute paths.

### Verify multiple files or build configurations side by side

Use `init --target NAME` to pin a translation unit to one verification
target. The same C++ source can also have multiple targets with different
compiler definitions. For example, in the configuration example above,
suppose rows 0 and 1 define `CHOICE` as 7 and 8 respectively. Check the
actual row numbers in `choices` before running these commands.

```sh
theseus init --target seven --entry 0
theseus inspect --target seven --function 'configured(int)'
theseus generate --target seven
theseus init --target eight --entry 1
theseus inspect --target eight --function 'configured(int)'
theseus generate --target eight
# Both targets retain their own selection.
theseus inspect --target seven --json
theseus inspect --target eight --json
```

For separate source files, replace `--entry 0` and `--entry 1` with
`--tu first.cpp` and `--tu second.cpp`. You can also supply separate
`--compile-commands PATH` values. Each scoped init saves a database path,
row index and identity in `targetEntries[NAME]` and makes that target
active. Pass `--target NAME` explicitly in scripts. The first init also
sets the shared default. Later `init` calls without `--target` update the
default for unpinned targets and leave the active target and all pins
unchanged. Existing projects continue using the shared selection until
you pin a target.

Agents can run `start` concurrently with different target names.
Translation happens first. When registering a new target, Theseus takes
an advisory file lock on `.theseus/project.write.lock` and merges the
current selections. If two registrations use the same name, one returns
`conflict`. Always pass `--target` for subsequent commands. The active
target is whichever was registered last. Existing checks can still report
`stale` if the project configuration changes during verification. Retry
from a stable configuration. Coordinate manual edits separately.

Changing a pin requires another `init --target NAME`. Review any resulting
translation differences before applying them. A stale or malformed pin
stops that target's request. Each receipt still covers its entire database,
so changing a database file can require refreshing several targets.

The [calendar example](Calendar.md) uses an explicit out-of-tree path and
a small client to make a static class-template member concrete. An uncalled
template body may have no executable declaration. In that case, add a
client or explicit instantiation to the real project build, regenerate
the database and select that entry.

## Supported command format

The native Lean reader accepts a nonempty JSON array. Each object needs
single-line `directory` and `file` strings and one of the following fields.

* `arguments` is an array of strings starting with the compiler name.
  Its argument boundaries are already explicit. Do not add shell quoting.
* `command` is a single string with Linux-style whitespace, single and
  double quotes, and backslash escapes. Quoted path components can contain
  spaces. Shell operators, substitution and response files are unsupported.

If Theseus cannot parse the arguments of one row, the choices show
`argumentError` for that row. Selecting it gives `invalid_input`. A different
row can still be selected explicitly, even in a mixed-toolchain database.

A relative `directory` starts at the database parent. Relative source
names, compiler paths containing a slash, include roots and forced headers
start at that working directory. The matching source spelling is kept for
Clang, including its effect on source macros. The driver must resolve to
the installed `clang++-22`, directly or through a matching `clang++` alias.
Clang's own `-MJ` fragments can name the resolved `clang` or `clang-22`
binary with `--driver-mode=g++`. These rows must resolve to the same installed
file. As with any database, the fragments must form a JSON array. The
recorded command is never passed to a shell or executed as a recipe.
Theseus invokes its installed driver separately with validated argument arrays.

| Option group | Supported profile |
| --- | --- |
| Source | Exactly one matching `.cpp`, `.cc`, `.cxx`, `.C` or `.c++` file, or explicit `-x c++` or `-xc++` before the input. An optional `--` ends option parsing. |
| Language | Explicit `-std=`, `--std=` or `--std` followed by `c++20`, `gnu++20`, `c++2a` or `gnu++2a` |
| ABI | x86-64 Linux or Apple Silicon macOS. Explicit `-target` or `--target=` accepts `x86_64-linux-gnu`, `x86_64-pc-linux-gnu`, `x86_64-unknown-linux-gnu`, `arm64-apple-darwin` or `arm64-apple-macosx`. Both Apple triples may end in a version. |
| Driver | `-m64`, `-arch arm64`, `-arch x86_64`, `-mlinker-version=`, `-mmacos-version-min=`, `-mmacosx-version-min=`. Versions have one or more decimal components separated by dots. |
| Search and macros | Ordered `-I`, `-isystem`, `-iquote`, `-idirafter`, `-D`, `-U`, `-include`, `-imacros`, `-isysroot` with separate or joined values, plus `--sysroot=DIR` or `--sysroot DIR` |
| Build options | `-O` and levels 0–3, g, s, z, `-g` and levels 0–3, ordinary `-W` diagnostics, `-pedantic`, `-pedantic-errors`, `-pthread`, `-stdlib=libstdc++`, `-fPIC`, `-fPIE`, `-fpic`, `-fpie`, `-fexceptions`, `-frtti`, `-fno-omit-frame-pointer`, `-ffp-contract=off` |
| Discarded outputs | `-c`, `-MD`, `-MMD`, `-MP`, separate `-o FILE`, and `-MF`, `-MT`, `-MQ`, `-MJ` with separate or joined values |

The option list describes import only. Each operation still requires
[support in the execution model](Selection.md#correspondence-and-limits). A system include may be tracked
for freshness while the selector only indexes user declarations. Consider
the actual user include configuration when bringing in an upstream header.
A driver wrapper, `-m32`, `-fwrapv`, `-Xclang`, a precompiled header,
a different standard or another unrecognized flag gives
`unsupported_option`. Inspect that flag's meaning. Removing it from a
handwritten command would verify a different build.

Clang can automatically select a neighboring `.pch` or `.gch` for
`-include`. Theseus checks the driver's plan before preprocessing and
rejects this case. On macOS, Clang's `-MJ` output can spell the native
`arm64-apple-darwin` target as `arm64-apple-macosx28.0.0`. Theseus preserves
the recorded target, deployment version and linker version in argument
order and hashes the configuration files selected by the driver. Implicit
driver configuration files remain unsupported for Linux targets.
Unset `CCC_OVERRIDE_OPTIONS` before importing. For code expanding
`__DATE__`, `__TIME__` or `__TIMESTAMP__`, use the same fixed
`SOURCE_DATE_EPOCH` when building and verifying. Without a fixed epoch,
Theseus enables Clang's `-Werror=date-time` during preprocessing. If a
diagnostic pragma could suppress that check, Theseus compares preprocessing
at two fixed dates against the actual output and rejects any difference.

## Revalidation and recovery

`source.json` contains the SHA-256 digest of the database, the selected
entry, Clang version and executable digest, relevant include and compiler
environment variables, and byte digests of all Clang `-MD` dependencies,
including system headers. The separate `-MM` list locates user declarations.
GNU Make spaces, continuations, escaped number signs and dollar signs are
decoded as data. Two additional SHA-256 digests cover the effective build.

* `driverPlanHash` covers the `-### -fsyntax-only` report, including implicit
  search paths and the effective target.
* `preprocessedHash` covers Clang's `-E -dD` output including macro definitions.
  For example, splitting a hard link can change how often a `#pragma once`
  header is read while preserving every path and byte digest. The temporary
  preprocessed file is removed after hashing.

The reader uses GNU `sha256sum` with NUL delimiters and a 120-second
deadline per Clang invocation via `timeout`. The installed compiler and system
environment are trusted inputs. This is a conservative receipt. Even edits
to unrelated database rows and comments in an excluded header can require
a refresh. Regenerate the database after changes to the project build recipes.
The checker cannot certify that stale build recipes were rerun.

| Outcome | Next action |
| --- | --- |
| `invalid_input` | Correct malformed JSON, missing values or unterminated quotes in the build generator and regenerate. |
| `missing_input` | Check the database, working directory and selected source. Reconfigure the tree if it moved. |
| `import_failure` | Read the Clang diagnostic, including the missing header name. Run `cmake --build build` or the appropriate generating target. |
| `stale` with entry choices | Review the new command and rerun `theseus init --compile-commands PATH --entry INDEX`. Include `--target NAME` for a pinned selection. |
| `stale` with a translation diff | Review `theseus generate --json`. If intentional, run `theseus generate --apply` and `theseus check --changed`. The author files are preserved. |
| Lock drift after an intentional edit | Compare the old and new lock, use `theseus lock --update-source` only for the unchanged claim, then `theseus verify`. |

For a focused development test of CMake and Clang-generated entries,
generated headers, flag order, preprocessing and rejected options run
`lake env lean --run tests/terminal/Database.lean` from a built checkout.
The separate [selection exercise](Selection.md) checks the complete installed
path through an incompatible configuration and restoration.
