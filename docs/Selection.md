# Select a declaration and inspect a lifetime change

Use a built [terminal distribution](Terminal.md) with its `bin` on `PATH`.
Run each example in a new directory. The CMake projects, including the
headers and proof files used below, ship under `examples/terminal`.
The two deliberately failing commands in each exercise show diagnostics.

## Which overload and which bodies?

```sh
sdk=$(dirname "$(dirname "$(command -v theseus)")")
app=$(mktemp -d)
cp -R "$sdk/examples/terminal/selection/." "$app"
cd "$app"
cmake -S . -B build -G Ninja -DCMAKE_CXX_COMPILER=clang++-22
cmake --build build
theseus init
theseus inspect --function choose --json
theseus inspect --function 'sample::choose(int)' --target intChoice
theseus inspect --function 'runner(int)' --target run --json
```

The bare name reports `ambiguous` with `sample::choose(bool)` and
`sample::choose(int)`. The explicit choice comes from `library files/values.hpp`
line 5. The actual `runner(int)` closure contains the integer overload.
The other overload, `sample::via(int)` and `sample::evaluate(int)` appear in
`excluded`. Now change which declarations the caller requires.

```sh
sed -i 's/sample::choose(x)/sample::via(x)/' client.cpp
cmake --build build
theseus inspect --function 'runner(int)' --target run --json
```

The compiler accepts the edit. Theseus reports `unsupported` at
`values.hpp:8:5` for a `SwitchStmt`. The `chain` includes each call site
and the selected definitions along the path from `runner` through
`sample::via` to `sample::evaluate`. No proof attempt can make this missing
translation rule valid. Undo the disposable edit to inspect the old closure.

```sh
sed -i 's/sample::via(x)/sample::choose(x)/' client.cpp
theseus inspect --function 'runner(int)' --target run
```

### Reading the selection record

| JSON field | Interpretation |
| --- | --- |
| `entry` | The chosen database row, working directory, input spelling and effective Clang flags. |
| `signature`, `key`, `file`, `line`, `column` | The concrete declaration and symbol. Use the signature to select it again. |
| `parameters`, `result`, `clangType` | Clang's parameter names, displayed types and spellings, result spelling and function type. |
| `static`, `receiver`, `owners` | A static member has no receiver. The class record includes instantiated aliases and whether the physical layout is required. |
| `included`, `paths`, `layouts`, `modeledSymbols` | Reachable functions, discovery paths, projected records and all emitted symbols including lifecycle functions. |
| `excluded` | Other concrete body signatures in the user declaration catalog. System declaration roots and dependent patterns lie outside the catalog. |
| `occurrences` | Source expressions in each included function, with `key`, `signature`, file, line, byte column, Clang kind and operator. The first component of `path` indexes `included`. Subsequent components are child indices in that body. Macro text is labeled `macro_expansion`. |
| `build`, `translation` | Build evidence and a digest of the generated module. The module and evidence are rederived on refresh. |

For example, selecting the instantiated Gregorian calendar member yields
`owner = boost::date_time::gregorian_calendar_base<Parts, int>`,
`static = true`, `receiver = null` and a `year_type` parameter resolved to
`int`. The owner is declared in `gregorian_calendar.hpp` and the function
body originates at line 169 of `gregorian_calendar.ipp`. With the
ring-span-lite observer, `empty() const` is selected at line 563 and
`layouts` contains both the concrete ring and its empty popper.
In the selection exercise, paths starting at `0` belong to `runner(int)`
in `client.cpp`. Paths starting at `1` include the return expression in
`sample::choose(int)` in the header. One line can have several expressions.
Two instantiations can share a source line. Use the declaration key and
path in the current import to distinguish them.

## Which permission does delete need?

```sh
sdk=$(dirname "$(dirname "$(command -v theseus)")")
app=$(mktemp -d)
cp -R "$sdk/examples/terminal/lifetime/." "$app"
cd "$app"
cmake -S . -B build -G Ninja -DCMAKE_CXX_COMPILER=clang++-22 -DCMAKE_EXPORT_COMPILE_COMMANDS=ON
cmake --build build
theseus init
theseus inspect --target release --function 'Retirer::release(int*)'
theseus generate
cp Spec.lean Proof.lean verification/release/
theseus lock
theseus check
theseus verify
```

The editable `Spec.lean` and `Proof.lean` here are worked examples.
The generic draft has no guess for this method's void return and effects.
The claim begins at invocation with gathered arguments, a live direct
receiver, an ordinary continuation, two free allocation indices and
either null or a plain scalar dynamic int allocation. It proves normal
return, receiver preservation and a frame for all other old blocks.
The indexed rule consumes the generation-zero scalar cell and its owner
ticket on deletion. Any disjoint logical frame survives the call. The
physical theorem covers arbitrary values and proves the old location
rejects loads after deletion. Both private parameters expire on return.
This is the method invocation, with the receiver and argument already
evaluated. It makes no claim about evaluating the caller's argument expressions.

The four author-marked `cpp_inspect` checkpoints refer to line 3. The
first two distinguish null and a live allocation. Null keeps the old
storage. The third records the transfer of ownership before the delete.
The fourth checks the stale load after the release. To simulate an author
mistakenly using only a cell loan, alter one intermediate assertion with
the public specification still locked.

```sh
sed 's/heap γ m ∗ required γ x (some j)/heap γ m ∗ slice γ ⟨j,0⟩ 0 [x]/' Proof.lean > verification/release/Proof.lean
theseus check
```

Expect `lean_error` at `Dynamic.reclaim`. Its premise includes
`owner γ j (.dynamic false) .int 1`, which the loan lacks. Copy the
printed goal ID for `heap γ m ∗ slice` into the following command.

```sh
theseus explain GOAL_ID --json
```

The point has an author-supplied before marker and three Clang alternatives
for the delete, its implicit load and the reference to the pointer. The
marker records where the author relates the proof to the source. It does
not establish a new source correspondence theorem. Missing proof resources
alone give no evidence of a dangling pointer. Here `App.Witness.loanOnly`
additionally uses the public `Dynamic.Allocated.borrow_cannot_delete` law
to disprove the proposed ownership transfer for a fresh allocation of 17.
The proof `App.Witness.actual` instantiates the checked invocation for both
null and block 2, with receiver block 1.

Restore `required`, which pairs the owner and the loan, and use the
`Dynamic.reclaim` step already in the worked proof. Then test a source
edit in this disposable project.

```sh
cp Proof.lean verification/release/
theseus check --changed
theseus replay
sed -i 's/delete p;/delete[] p;/' release.cpp
theseus replay
cp "$sdk/examples/terminal/lifetime/release.cpp" .
theseus replay
```

The intermediate replay reports `stale`. The saved claim concerns a
scalar allocation. Keep the contract fixed and reject that implementation
edit. The last replay checks the original code again.

## Same function, two builds

The installed `configuration` project compiles `selected value.cpp` twice.
Both configurations depend on `policy.hpp`, which includes a CMake-generated
`generated headers/config.hpp`. The compiler flag selects the value returned.
The supplied proof states that every signed int argument returns 7 and the
one private parameter slot is retired. It includes a call with argument 42.

```sh
sdk=$(dirname "$(dirname "$(command -v theseus)")")
app=$(mktemp -d)
outside=$(mktemp -d)
cp -R "$sdk/examples/terminal/configuration/." "$app"
cd "$app"
cmake -S . -B build -G Ninja -DCMAKE_CXX_COMPILER=clang++-22
cmake -S . -B "$outside" -G Ninja -DCMAKE_CXX_COMPILER=clang++-22
cmake --build build
cmake --build "$outside"
theseus init --json
theseus init --compile-commands "$outside/compile_commands.json" --json
```

Both `init` commands report `ambiguous`. Read `choices[].argv` in each
response. In the tested Ninja output, entry 0 has `-DCHOICE=7` and entry
1 has `-DCHOICE=8`. Substitute the reported indices if they differ.

```sh
theseus init --entry 0
theseus inspect --function 'configured(int)' --target chosen
theseus generate
cp Spec.lean Proof.lean verification/chosen/
theseus lock
theseus verify
theseus init --compile-commands "$outside/compile_commands.json" --entry 1
theseus replay
```

The last command reports `stale`. The diff changes the imported literal
from 7 to 8. Review the diff before deliberately refreshing the source
in this disposable copy. Keep the original property.

```sh
theseus generate --apply
theseus lock --update-source
theseus verify
```

The Lean diagnostic shows an expression containing 8 with the obligation
to produce `Value.num 7`. A type mismatch on its own tells you this proof
failed. The regression separately verifies a result of 8 for the second
configuration, including the concrete input 42. Restore the first entry.

```sh
theseus init --entry 0
theseus generate --apply
theseus lock --update-source
theseus replay
```

The native acceptance test also converts the first CMake row's actual
reported argv into an `arguments` entry, making the path to the generated
headers relative to the build directory. It checks that the emitted
program is identical and still proves the locked mathematical property.
It edits and removes a generated header in a disposable tree, changes
the source in a semantics-preserving way, and checks malformed inputs
and an unsupported compiler option. To rerun from the development checkout,
point the test at an installed binary.

```sh
lake env lean --run tests/terminal/BuildControl.lean "$(command -v theseus)"
```

One local run used Lean 4.37.1, Clang 22.1.2, CMake 4.2.3 and Ninja 1.13.2
on x86-64 Linux. The timings below are elapsed time for individual CLI
invocations, including process startup. These are single observations.

| Check | Result | Elapsed |
| --- | --- | ---: |
| Initial claim under `CHOICE=7` | `verified` | 16.86 s |
| Generated header changed, then missing | `stale`, `import_failure` | 0.24 s, 0.13 s |
| Equivalent `arguments` row, fresh check | `checked` | 1.65 s |
| Preserving edit after explicit source update | `verified` | 16.89 s |
| Same claim after switching to `CHOICE=8` and updating source | `lean_error` | 7.68 s |
| New claim returning 8, separate target | `verified` | 17.10 s |
| Original lock and translation restored | `verified` | 16.75 s |

## Correspondence and limits

The trusted source path uses one Clang 22 AST dump with the selected
compilation database arguments. The normalizer and translator consume
that dump. The `-MM` user-file list controls which roots enter declaration
lookup. The broader `-M` list includes system files and ignored user bodies
for invalidation. Include lookup, macro definitions, static assertions,
type checking, overload resolution and template instantiation still run
on the whole translation unit. Clang's JSON layout and location conventions
are part of the trusted interface. Lean checks the theorem over the
translated program. Neither compiler correctness nor binary equivalence is proved.

The projector follows direct declaration IDs and their definition symbols.
It retains complete executable trees, concrete aliases, field order,
initializers, constructors, destructor obligations and exception
specifications for required records. A selected instance method uses the
record reader and synthetic receiver.

The declaration catalog and dependency walk use Clang's original
`CXXMethodDecl` for a static member. At the boundary of the existing
direct-function reader, `Header.project` changes its declaration kind
to `FunctionDecl` in the in-memory projection when Clang reports
`storageClass = static`. For a separate definition, the qualifier can
come from the previous declaration with the same owner and symbol, linked
by Clang's `previousDecl` ID. It retains the ID, mangled symbol, parameters,
source range and entire body. No C++ wrapper is generated. The callee
reader admits a qualified direct call like `M<int>::positive(x)`.
An object expression can have effects even when the method is static.
The regression in `tests/terminal/Selection.lean` checks that
`(++x, m).positive(x)` fails with `unsupported callee`, preserving the
requirement to account for the increment.

For an inline static method of a concrete class template specialization,
the projector matches both the owner and the method's Clang declaration
ID. It takes preceding typedefs and type aliases from that specialization.
The reader uses the supported scalar aliases only while translating that
method. For example, two calls with the same spelling `value_type *` can
have distinct `unsigned char *` and `int *` parameters in one program.
This needs no receiver layout. A local alias that shadows the class alias,
a conflict with a known type, or an unsupported scalar such as `short`
fails translation. A separately defined method cannot rely on this lookup.

For direct functions, the projector also recognizes a limited use of
unscoped class enumerators. It matches a unique declaration ID, name and
enum type. Clang must provide an explicit evaluated `ConstantExpr` whose
value lies in `[0, 2147483647]`. One surrounding conversion to `int` or
`unsigned int` at the declaration is allowed. A direct array index or an
implicit conversion to `int` becomes an integer literal. A conversion to
`unsigned int` keeps the cast around the literal. The original reference
in `source.json` retains the source text and an `enumerator` object with
the name, type and numeric value. Clang's temporary IDs stay local to the
translation. Scoped enums, a fixed underlying type, implicit enumerators,
negative values and enum objects remain outside this rule. A class with
an enum need not have an imported layout to supply a constant.

Keep these limits in mind.

* Supply an actual compiled caller or selector for a missing specialization.
  A template pattern alone has no concrete executable body.
  Clang's JSON can encode both `true` and the largest unsigned 32-bit
  integer as `-1`. The selector uses the template parameter type, including
  for explicit specializations. An unresolved non-type argument such as
  a deduced `auto` appears as `?` and blocks selection.
* A short type such as `T&` can refer to several user declarations with
  the same suffix. A unique match must survive inspection of the whole
  user catalog, even if only one of those records has a field read.
  Spell out the namespace on the type to resolve a collision. Instance
  methods need an inline definition in the record. A statement spliced
  from a different file with `#include` inside a function is unsupported.
* User roots are required for selectable definitions. A function provided
  only through a system-classified include can be absent. Calls needing a
  missing body fail. The model assumes the standard allocation runtime,
  no hidden system startup effects relevant to the claim and no replacement
  operators linked elsewhere. Project replacement new/delete and class
  allocation operators are rejected on affected operations.
* Function contracts start at an explicit invocation. Global variable
  reads, indirect calls, virtual dispatch, base-class layouts, anonymous
  scopes and unsupported record operations fail conservatively. An explicit
  user global definition, inline static data initializer or attributed
  startup or teardown function also blocks the main-entry workflow. Two required
  origins with the same filename are rejected to avoid ambiguous source labels.
* Lookup is confined to one translation unit. A declaration such as
  `int helper(int);` with its only definition elsewhere gives no call model.
  The separate `theseus import --link` workflow has its own source receipts.
  See `docs/HeaderImport.md` in the source checkout for its supported cases.
