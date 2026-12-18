# A named C++20 interface and its importer

The [example](../examples/modules) uses one exported aggregate, a function
taking it by reference, and an exported integer with dynamic initialization.
The importer's own global initializer increments that integer. The result of
42 checks the shared variable and the identity of the mutated field.

```sh
lake build
.lake/build/bin/theseus --trace --module examples/modules/counter.cppm examples/modules/main.cpp
```

## What does the frontend link?

The [reader](../Theseus/Frontend/Modules.lean) asks Clang to write a precompiled
interface to a private temporary directory. It reads the interface AST and
type-checks the importer against that interface. It never links or runs
native code. The filename stem must be the simple module name. The importer
has one import before all other declarations. Includes, partitions,
re-exports, multiple importers and general cross-unit redeclarations are
outside this model.

Clang validates visibility and reachability under N4861
[module.import](https://timsong-cpp.github.io/cppwp/n4861/module.import) and
[module.reach](https://timsong-cpp.github.io/cppwp/n4861/module.reach).
The reader collects directly exported declarations. Importer references
carry dump-local IDs. A reference outside the importer must resolve uniquely
by declaration kind, name and full type. A data member resolves by its
exported aggregate and field name. Unrelated local declarations keep distinct
IDs even if a compiler process reuses an ID string. The module's function
symbols have their own namespace, including internal-linkage functions. This
implements the identity distinction in
[basic.link](https://timsong-cpp.github.io/cppwp/n4861/basic.link).
The linker tracks references in ordinary children and array fillers.

## What does the machine initialize?

The typed program contains the linked definitions, module name, exported
symbol identities and two ordered lists of globals. The supported globals
are non-inline, non-thread-local mutable integers with a literal, an ordinary
non-constexpr call, or an increment or decrement initializer. Static
initialization installs literal values and zeroes other destinations before
any dynamic initialization. The `initModule` rule schedules a separate
`initUnit` for the interface and then the importer. `module_init_order`
checks this order. Each dynamic initializer runs in Lean, with the same
expression, storage and call rules as the rest of the program. Main runs
after both units.

The implementation chooses eager dynamic initialization without optional
promotion to static initialization. This is a restricted case of
[basic.start.static](https://timsong-cpp.github.io/cppwp/n4861/basic.start.static)
and [basic.start.dynamic](https://timsong-cpp.github.io/cppwp/n4861/basic.start.dynamic).
Exact test oracles avoid differences allowed by early initialization.
The importer depends on the interface. Ordered initializers within each
unit follow source order. There are no user-defined static destructors.
Clang's interface generation, the AST linkage checks, and matching export
identities lie outside the Lean execution proofs.
