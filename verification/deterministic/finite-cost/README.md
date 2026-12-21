# Static accounting for the public two-bit stack

The [library and client](../../../tests/framework/finite/README.md) use
four short proof commands. The five positive modules cost **394 authored
tokens**, including 290 for the supplied model. Charging all seven finite
framework modules raises this to **5,795**. No independent library has
qualified those modules for a shared deduction here.

This inventory complements the [development driver](../development/catalog.py),
which checks registered module paths, imports and build order. It prices
the source and describes what each command receives. **No Phase 12
first-attempt, timing or transfer credit follows.** The public client
needed a generic retirement lemma during development. The earlier
resource failure remains recorded in the library guide.

## Read the inventory

From the repository root, set `out` to the real directory containing
`StackHeader.lean` and `StackProgram.lean` from the public native imports.
Only these two named files are read there. The [reader](check.py) and
[mutation tests](test.py) do no elaboration, import, replay or timing.

```sh
d=verification/deterministic/finite-cost
python3 -IB -W error "$d/check.py" "$out"
python3 -IB -W error "$d/test.py" "$out"
```

If the translations are absent, these are the import and readback
steps from [check.sh](../../../tests/framework/finite/check.sh) with
the installed project CLI. Use a new output directory. The reviewed
output includes the Ubuntu Clang 22.1.2 stamp and exact relative paths.
A different stamp or changed bytes require review.

```sh
set -eu
out=$(mktemp -d)
src=tests/framework/finite
tool=.lake/build/bin/theseus
for pass in --write ''; do
  "$tool" import "$src/stack.hpp" "$out/StackHeader.lean" --name BitStack.header --library --declarations $pass
  "$tool" import "$src/client.cpp" "$out/StackProgram.lean" --name BitStack.program --link "$src/stack.hpp" --declarations $pass
done
```

[inputs.sha256](inputs.sha256) pins the source closure, the build
metadata, the assignments and both translations. `@` identifies a file
in `out`. [stack.py](stack.py) checks the source and declaration stamps,
the six unique reference keys, the identical header bodies at the start
of the program and the nine ordered calls on the same storage local.
It tabulates the expected finite rows from the reviewed state list,
alphabet, bit encoding and transition meaning. This small calculation
is outside the prover. It does not evaluate C++ or inspect a proof term.

## One provider site, 36 obligations

[StackProvider](../../../tests/framework/finite/StackProvider.lean)
accepts a real `Header.Linked header p` and invokes
`cpp_verify finite using link`. The [generic tactic](../../../Theseus/Framework/FiniteMode.lean)
builds `Table.mk`, checks `Sound`, enumerates the domain and looks up
each function by its modeled reference key. Each row needs `Direct.prove`
for the selected body. The public projection uses `RefSpec` on canonical
caller-owned storage. There are six functions and one provider theorem.
The following zero-based IDs index the expected table in the report.
Shared proof input is counted once.

| Header operation | ID | Effects by input | C++ lines | Tokens |
| --- | --- | --- | ---: | ---: |
| stack_open | 0 | raw to empty | 8 | 19 |
| push_zero | 8–14 | 3 writes, 4 refusals | 6 | 28 |
| push_one | 15–21 | 3 writes, 4 refusals | 6 | 30 |
| stack_pop | 22–28 | 6 removals, 1 underflow | 10 | 46 |
| stack_size | 29–35 | 7 unchanged | 6 | 30 |
| stack_close | 1–7 | 7 releases | 5 | 16 |

Each method takes the lines after the previous body through its closing
brace. Opening carries the preamble. The separate client costs 17 lines
and 127 tokens. Its row IDs in order are 0, 8, 16, 12, 33, 26, 23, 22, 1.
The replies 1, 1, 1, 0, 2, 1, 0, 2, 0 give 20,120,111 in the supplied
decimal encoding and leave raw zero. This single example supplies a
witness. [FiniteSequence](../../../Theseus/Framework/FiniteSequence.lean)
separately composes arbitrary legal finite words on one cell with
`mem.blocks.size ≤ 2^31`, returning the original memory, generation
and frame. There is no class destructor or dynamic allocation.

## Which inputs are visible

* [StackModel](../../../tests/framework/finite/StackModel.lean) supplies
  the encoding, invariant domain, mathematical transition, names and
  client answer. Its `deriving DecidableEq` is visible and charged.
  The provider has the form of a specification-only invocation. It
  imports the whole model, including the client answer. The existing
  [audit](../../../tests/framework/finite/StackAudit.lean) excludes an
  answer dependency from `operations`.
* [StackClient](../../../tests/framework/finite/StackClient.lean) takes only
  `publicAPI : Interface api program`. The tactic
  `cpp_client finite using publicAPI` selects public steps from the
  actual calls with a maximum of 64 calls after construction, including
  release. The open client imports no provider, separate header module,
  link or execution witness. **Its program includes the six header
  bodies.** `StackModel` and generic implementation laws are visible too.
  The tactic has contract-only syntax. Strict isolation of available
  information remains unestablished.
* [StackLink](../../../tests/framework/finite/StackLink.lean) uses
  `cpp_finite_link operations with caller`. Its general law demands key
  coverage and a full header link and provides `VerifiedMain` and
  `NormalResult`. [StackWitness](../../../tests/framework/finite/StackWitness.lean)
  uses `cpp_finite_witness 1024` for existence.
  [StackControls](../../../tests/framework/finite/StackControls.lean)
  separately applies `linked.exactResult witness o` by hand. This costs
  24 tokens including its statement. The six negative results are also
  handwritten. The incomplete alphabet in `missing` removes pop and
  retains size.
* The source audit fixes four theorem signatures and entire proof tails,
  63 named declaration headers in the 14 reviewed files and 159
  registration-like source lines across project imports. These include
  options, derived instances, macros and local BI declarations. The seven
  finite modules contain nine tactic entries and three local BI lines.
  Review found no stack-specific cases or registrations in that machinery.
  The reader rejects stack names, method spellings and answer literals
  in project support and the CLI. Indirect and encoded dependencies cannot
  be excluded by text matching. The older `explicit_invocation` recognizer
  returns false for both extended syntaxes. No legacy classification is
  changed.
* The controls alter pinned bytes and also exercise checks after loading.
  They inject helpers, a registration in a transitive import, library
  names in general machinery, a supplied result, a repair, provider
  exposure and an omitted charge. They also perturb the model, lookup
  keys, header prefix, call order and audit root set.

## Prices

[sites.json](sites.json) partitions each reviewed module into complete
inclusive line ranges. Each entry gives its end, primary category and
site. S, C, M, R, I, L, P, T, H and Z mean setup, specification, model,
representation, invariant, domain law, proof, adapter, hint and audit.
Options count as hints. The tactic applications count as adapters.
The [span reader](../applications/costs/spans.py) and
[project meter](../../../scripts/framework_measure.py) must agree per
module and on the union. M below counts proof, adapter and hint tokens.
U also includes specifications, models, representation, invariant and
domain laws. Total adds setup and audit. Lines include comments and layout.

| Scope | M | U | Total | Lines |
| --- | ---: | ---: | ---: | ---: |
| StackModel | 0 | 290 | 306 | 45 |
| StackProvider | 8 | 31 | 50 | 12 |
| StackClient | 8 | 35 | 55 | 13 |
| StackLink | 4 | 15 | 35 | 11 |
| StackWitness | 10 | 23 | 39 | 13 |
| Positive modules | 30 | 394 | 485 | 94 |
| StackControls | 256 | 348 | 362 | 43 |
| StackAudit | 4 | 4 | 525 | 41 |
| Finite framework | 3,987 | 5,401 | 5,754 | 517 |
| All 14 modules | 4,277 | 6,147 | 7,126 | 695 |

Selection costs 79 tokens in `FiniteMode` and 90 in `FiniteClient`.
The client retirement proof costs 200. `FiniteLink` charges 81 for
coverage and 183 for assembly and the macro. `FiniteWitness` charges
30 for its macro. Within already counted support, selection spans cost
484, header linkage 321, client tactics 240, adequacy 445, witness 230
and native import 640. These slices expose costs within larger modules
and must not be added a second time.

Counting full project Lean imports before generated files gives 176,981
tokens for the provider and 175,850 for the client. They share 175,086.
Adding the client costs 764 and adding the provider in reverse order
costs 1,895. Both orders reach 177,745. The full proof and audit closure
costs 180,634 including 173,508 in 87 further modules. The CLI shares
127,431 with that closure and adds 48,678. The project Lean union totals
**229,312 tokens in 20,066 lines across 122 files**. Unused definitions
within reachable files are retained.

Generated header and program text add 4,227 and 7,679 tokens separately,
72,959 bytes together. Their repeated header is present in both files.
The shell runner costs 515 tokens, including 89 for translation and 120
for audit and replay, excluding whole comment lines. Python accounting
tools are reported separately and do not participate in verification.
External Lean, Iris and Std imports, Clang, compiler and object costs,
failed-attempt work and proof term sizes remain outside the source prices.
