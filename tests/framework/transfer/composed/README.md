# Two different signed operations in one return statement

The public proof [PublicCalls](../PublicCalls.lean),
[PublicEntry](../PublicEntry.lean) and [PublicTrace](../PublicTrace.lean)
is unchanged. Its ordered source digest is
`458857079bc06396e27ff8b1980b789a012b6913ea31447d4182a4a0690d6caf`.
Both consumers use the same header order and literal. The second
consumer reverses the nested operations and moves the inner call.
The result changes.

| Actual entry | First call | Next call | Normal result | Slots | Event word |
|---|---|---|---:|---:|---|
| [Credit](Credit.cpp) | series(3) = 8 | charge(8) = 4 | 4 | 3 + 1 | empty |
| [Empty](Empty.cpp) | charge(3) = 0 | series(0) = 0 | 0 | 1 + 3 | empty |

## Check the examples

From the root of a pinned project with the importer, Lean 4.37.1 and
project libraries installed, ensure the scalar and recurrence modules
are available. Use an unused absolute path with an existing parent.

```sh
lake build Theseus.Framework.ScalarCall Theseus.Framework.Recurrence
case_dir=tests/framework/transfer/composed
out=/tmp/theseus-two-calls
bash "$case_dir/check.sh" --plan "$out"
bash "$case_dir/test-check.sh"
bash "$case_dir/check.sh" --check "$out"
```

The script uses Bash 5, GNU core utilities and GNU time. Each process
has one Lean thread, a 235 second limit and 12,500,000 KiB of virtual
memory. The plan reads local source imports. The check imports the
[aggregate](Both.hpp) and both clients with declarations, then reads
the files back. Each executable has its own `RecurrenceSource`.
The script builds 10 common modules and 10 per client. It stages one
copy of every required local import in each build and replay directory.
Keep the two executable scopes disjoint.

The development check used individual commands, an existing build and
the original compiled public modules. It confirmed both native links,
both answers and all six order and outcome controls. Named replay
acknowledged **15 modules per executable**, omitting three already
compiled public modules and two audit helpers from the requests.
Reading each audit found all 20 local modules. A first request with a
search path containing both a directory and its subdirectory missed
`CreditRun`. A single directory of byte-checked copies resolved it.
The combined shell recipe requests all 20 names per executable.
Its 42 commands and six plan perturbations were checked statically.

## What the client needs

[BindCalls](BindCalls.lean) accepts declaration metadata, the two source
names, the input and the two exception specifications. Both default
to `noexcept`. It selects unique free definitions, checks their modeled
signed signatures and obtains the call sites from the selected entry.
The successful dependent result supplies the equality for the entire
return block, typed literal, exact keys and actual initial machine
state. No caller supplies locations or declaration numbers.
The binder requires an ordinary nonconstant integer main with no
parameters, no module initialization and one nested return. Reference
arguments, additional statements and methods lie outside this rule.

The [first](CreditQuery.lean) and [second](EmptyQuery.lean) queries
state both operation results, costs and histories explicitly. Each
uses `calls.pending` once to consume the two contracts and room proof.
Both exclude the opposite order even with arbitrary source positions.
The earlier [same-key example](SeriesBound.lean) uses the same binder.
Compile it separately against `RecurrenceSource` from the
[series example](../../../../verification/deterministic/transfer/client.md#public-development-check)
with only the three public modules and `BindCalls`. It checks both
signatures, literal and exception controls. It does not enter either
of these proofs.

## What the providers establish

[Charge](Charge.lean) proves the [by-value debit](Toll.hpp) for every
signed 32-bit input and every executable linked to the header.
The negative and small cases return zero before any subtraction.
The proof uses the scalar tactics, a branch predicate and arithmetic.
[ScalarProvider](ScalarProvider.lean) turns a single integer layout
and a scalar contract into the indexed invocation using an empty view.
The view reads no elements. The proof transports every earlier block,
keeps an arbitrary disjoint frame and accounts for retired private slots.

The [series proof](../../synthesis/RecurrenceSeriesCall.lean) is
elaborated under each actual translation. It handles inputs from
0 through 50,000. [Install](Install.lean) proves `Header.Linked`
and projects the recurrence invocation. The [credit link](CreditLink.lean)
and [empty link](EmptyLink.lean) supply these proofs to their respective
queries. Each safety theorem covers all permitted steps. Separate
[credit](CreditRun.lean) and [empty](EmptyRun.lean) witnesses use kernel
reduction. The [credit audit](CreditAudit.lean) and [empty audit](EmptyAudit.lean)
prove the exact equivalence for terminating walks, reject the other
result and follow the private and opaque dependencies. Both open
proofs see imported body syntax. Neither imports provider proofs.
The provider proofs, explicit call specifications, installations and
audits count as authored work. Both applications are public development
examples. They earn no first-pass or independent transfer credit.

## Why matching object bytes are insufficient

An optional comparison uses the direct import inventory and the
transitive audit readback. Run this from the same root while the
dependencies are still present.

```sh
v=verification/deterministic/transfer
python3 -IB "$v/contexts.py" "$out"
python3 -IB "$v/test_contexts.py" "$out"
```

The [comparison](../../../../verification/deterministic/transfer/contexts.py)
retains each module name, object hash, ordered direct imports and their
recursive identities. The shared external input is the digest of the
entire installed module map reached by the two audits. A change there
invalidates all identities. Directory names alone do not affect local
identity. The two maps had 2,815 external modules. Ten common local
modules kept their identities. Five more had identical object bytes
in this observation. `RecurrenceCases`, `RecurrenceActivation`,
`RecurrenceSeries`, `RecurrenceSeriesCall` and `Install` all depend
on the executable-specific `RecurrenceSource`. All five failed the
cross-program identity check. Eight additional inventory mutations
failed. Identical serialization is toolchain-dependent. The comparison
requires changed identities whether or not the objects match. It
assumes trusted capture and fixed installed inputs. It neither
authenticates the external inventory nor awards reuse or body credit.

## Whole-file source costs

The optional [source reader](../../../../verification/deterministic/transfer/quote.py)
uses the project lexer, the planned inputs and all three generated files.

```sh
python3 -IB "$v/quote.py" "$out/plan.tsv" "$out/generated"
```

| Direct Lean | Distinct files | Lines | Tokens |
|---|---:|---:|---:|
| Public proof and binder | 4 | 284 | 2,981 |
| Header provider and scalar bridge | 2 | 82 | 752 |
| Recurrence provider | 4 | 567 | 7,781 |
| Queries | 2 | 54 | 434 |
| Installation | 1 | 27 | 197 |
| Links | 2 | 38 | 256 |
| Witnesses | 3 | 45 | 323 |
| Audits and support | 4 | 146 | 1,655 |
| Union | 22 | 1,243 | 14,379 |

The common source accounts for 12,357 tokens. Either client adds
1,011. Compiling the recurrence provider and installer twice gives
22,357 tokens across the 27 handwritten compilation inputs. The
125 other project sources contribute 255,791 distinct tokens.
Three generated Lean inputs add 41,843 tokens in 4,007 lines.
The six C++ inputs total 478 tokens in 96 lines. Each inventory
read sees a 159-token observer. The separate series binding uses the
same 1,142-token adapter and adds 746 tokens with controls.
These whole-file totals exclude the Lean distribution, third-party
packages and build and measurement tooling. They measure source
exposure. They do not estimate author time or compare performance.
