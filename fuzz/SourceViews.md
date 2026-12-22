# Source selection and proof replay

## Development population, round 1

This opt-in property is separate from the [matched comparison and transfer
sets](../docs/FrameworkProtocol.md). The starting implementation is
`509b0b64bfcbb5d89ede1c4fb648d653248736f8`. Before trying the new prover,
fix the following population and expectations.

* Use Ephyra 0.0.1. Draw tuples in the order (declaration layout 0–3,
  caller scope 0–3, call form 0–2, spelling and spacing 0–31, input 0–78).
  Use four draws from seed 376117 for development and four from 376123
  after changes. Add the fixed tuples (0,0,0,0,0), (1,1,1,1,1),
  (2,2,2,14,77) and (3,3,0,31,78). Keep each draw, including repeats.
  Shrink only input and spelling/spacing, holding declaration order,
  scope, call form, control kind and failure stage fixed.
* The header defines an integer reference overload of `adjust`, a
  Boolean reference overload and an unrelated identity function. Vary
  declaration order, comments, spacing, local and formal spellings.
  Call the integer overload on a live initialized local. The caller may
  introduce a nested scope shadowing that local, a scope around the
  observation, or both. The result goes into a declaration, a later
  assignment or a declaration inside a taken branch.
* The integer operation adds two to the referent and returns twice
  the new value. The open proof must cover every linked program and
  every signed 32-bit input n for which 2(n + 2) also fits. The single
  call uses a canonical writable scalar and must return its permission
  at the same address and generation. No operand order changes the
  result. Run identical proof text against each fresh header. Verify
  the actual link to each translated caller separately.
* The independent execution oracle expects exactly 3n + 6. The caller
  returns 251 if the returned integer differs from twice the current
  local. Otherwise it returns their sum, which determines both integers
  uniquely. There are no unsequenced conflicting accesses, alias escapes,
  dynamic allocations, threads or exceptions. No native run uses a negative or
  out-of-byte result. All scalar intermediates are within the target
  bounds, including an independently initialized shadow local.
* Pair each case with a stale-file check and two fresh controls. Rename
  the integer function and its call, leaving the Boolean overload alone.
  Execution must still produce 3n + 6, while selection of the intended
  declaration must fail. Separately change the update to add three with
  the original signature and call. Execution must give exactly 3n + 9
  and the original proof must fail after selection. The largest expected
  result is 243. A parse failure, timeout, missing input or failed import
  never counts as a proof control. Distinguish a residual obligation from
  a Lean refutation.
* Compare the fixed result and the complete unrestricted companion
  search against that singleton and require matching GCC and Clang
  C++20 observations at both `-O0` and `-O2`. Keep predictions,
  observations and witness code outside the body proof environment.
  Count these as body proofs, with separate execution and linking
  evidence. There is no automatic client proof claim for this property.

## Checking the inputs

Run the generator check from the project root.

```sh
python3 fuzz/source_views.py --check
```

The [Ephyra generator](examples/source_views.rs) and
[driver](source_views.py) check generation, shrinking and replay. The
first four draws and four edges, including each control, have SHA-256
`1fddd8bffe24ecf176013393965e3f17f82af2d01708965570022b83d00395b2`.
The digest covers the sorted-key JSON list of tuples, exact header and
caller bytes, and oracle predictions in original, renamed and changed
order. The driver verifies this digest before proof campaigns too.

In the generator check, 256 draws at seed 376117 produced 256 distinct
source pairs and 48 normalized structures. For that last count the
driver ignores comments and spacing and normalizes literals and names.
The first diversity assertion expected 36 structures and failed. All
four selected orders of the three declarations survive normalization,
so four orders, four scope patterns and three call forms give 48.
The corrected assertion passes on the same inputs. There are four
caller branch patterns when only shadow checks and guarded calls count.

## What counts as a successful case

Each tuple produces a header and caller in a fresh directory. The driver
first writes a translation with a trailing header comment, then checks
that removing the comment invalidates both saved files. For both edited
controls it starts with copies of the original translations. In each
case the stale check must reject without modifying the saved file.
Native `--write` and read-only checks then run on the actual inputs.

The generated body file is identical in all three attempts.

```lean
import Theseus.Framework
import Library
open Theseus Theseus.Logic
namespace Views
theorem implementation {p : Program} (link : Header.Linked library p) (n : Int)
    (input : Fits n) (output : Fits ((n+2)*2)) :
    RefSpec p "adjust" n (n+2) ((n+2)*2) := by
  cpp_verify using link
end Views
```

The driver elaborates the caller translation and evidence after the
body attempt. An independent module uses the project's
[dependency traversal](../tests/LogicDependencies.lean) on types and
values, including opaque and private declarations. It checks the exact
specification, public rule, lookup transport, import barrier, link and
axiom allowlist. In particular the proof must depend on
`Definition.refSpec`, `Header.Linked.function` and `RefSpec.prove`.
The generated witness uses bounded kernel reduction
only for existence. On the changed update a separate theorem uses
that witness to refute the original closed result via `VerifiedMain.only`.
The missing callee control also proves absence of the requested key.

The first stdout line of a campaign names its evidence directory. It
contains versions, the pinned CLI, seed and draw labels, sources,
generated Lean files, commands, diagnostics, combined elaboration and
kernel timings, artifact sizes and a summary. Peak child memory is a
process-wide high-water mark in KiB. Runs use one Lean worker,
25 million heartbeats per declaration and 240 seconds per command.
The unrestricted search requires a complete result under 2,000 fuel
and 500,000 nodes. The driver counts complete triples, audited bodies,
audited controls, model sets and native observations separately.

## Reproducible control

After building `theseus`, `Theseus.Framework` and `Theseus.Library.Execution`,
use a single replay to reduce the deliberate update mismatch.

```sh
EPHYRA_REPLAY=376117:0 EPHYRA_TESTS=0 python3 fuzz/source_views.py --shrink
```

This is a synthetic control. At input 19 the original implementation
produces 63, the renamed implementation also produces 63 and the changed
implementation produces 66. The first replay reduced (3,2,1,25,19)
through (3,2,1,0,19) to (3,2,1,0,0). The same later assignment inside
a nested block survives. The final three executions produce 6, 6 and 9.
Each reduction repeats the entire positive and control checks. The
minimum is relative to the declared shrinker. The extra candidates
are recorded separately in `minimum.json` and the `reduction-*` folders.

Before location diagnostics the changed body left three arithmetic
goals. They concern representability of twice the new value, the final
store and the return value. The exact store goal is `n + 3 = n + 2`.
The driver now also requires the return expression's position, obtained
independently from the generated header. The obligation occurs there
when comparing the live value against the specification. Replaying the
reduction with source diagnostics moved all three goals from
`adjust.hpp:16:10` to `adjust.hpp:7:9` as the spacing shrank. The missing
callee fails earlier with `no matching definition`.

## Development results

Run from the root with the pinned toolchain. Unset `EPHYRA_REPLAY`
before the two batches. Keep `THESEUS` unset to copy the project CLI,
or supply the matching executable explicitly.

```sh
EPHYRA_SEED=376117 EPHYRA_TESTS=4 python3 fuzz/source_views.py --boundaries
EPHYRA_SEED=376123 EPHYRA_TESTS=4 python3 fuzz/source_views.py
```

Each positive row counts an open body and its linked specialization as
one task. The last three columns include the two fresh controls per
task. All were eligible. Every unrestricted search completed.

| Seed | Draws | Edges | First-attempt bodies | Lookup and arithmetic rejections | Stale files | Model sets | Native runs | Witnesses |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 376117 | 4 | 4 | 8/8 | 8 + 8 | 48 | 24 | 96 | 24 |
| 376123 | 4 | 0 | 4/4 | 4 + 4 | 24 | 12 | 48 | 12 |

The 12 positive source pairs cover 11 distinct headers, 12 distinct
callers, 11 normalized structures and four caller branch patterns. The
third fresh draw reused the header bytes of `376117:3` and the structure
of the first fixed edge. All proofs used the same 293-byte body file
(SHA-256 `27a445e48639d07ba81364cd44216a0a4ab35f5a5dd5c046d6425afd37d0ecd1`)
across three different normalized IDs for the integer formal and 11
return sites. No manual proof repair was needed on the positive cases.

These were development measurements with dependencies built and other
work running on the machine. Times are per positive body file in seconds
including process startup, elaboration, kernel checking and object output.
The audit is a separate Lean invocation. The source label elaborator
changed during development. These measurements concern the reference
rule that looks up an exact key. They do not measure label lookup.
After extending the import barrier to the new `Theseus.Applications`
namespace, a separate pass regenerated the same translations byte for
byte and rechecked all 12 positive proofs and audits. That pass and
the shrinker runs are outside the timing and success counts.

| Seed | Minimum | Median | Mean | Maximum | Median audit |
| --- | ---: | ---: | ---: | ---: | ---: |
| 376117 + edges | 0.692 | 0.728 | 0.733 | 0.773 | 3.336 |
| 376123 | 0.720 | 0.734 | 0.735 | 0.754 | 3.370 |
