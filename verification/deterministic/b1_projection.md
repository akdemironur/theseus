# Comparing proof methods at the same operation

The [shared runner](b1_projection.py) checks a matrix row against a
fixed digest and derives module graphs from registered public inputs.
Each arm projects just its selected proof into a private directory.
Dependencies, generated texts, the compilation of the measured module
and downstream controls have separate identities. The positive import
graph must close before the audit can load. A reviewed command names
the measured compilation. Checking its result requires the complete
recipe, including all dependencies and the recorded kernel checks.

## Pure reasoning

The [pure reader](b1_pure.py) compares three methods on five exact
operation types. Fixed rules use explicit rewrites and bounded
arithmetic tactics. Directed proofs use `cpp_pure` with the selected
triggers. Certified proofs replay affine or modular derivations or
a sequence equality path. The proof module has no access to the
certificate generator. The tables count comment-stripped tokens in
the measured Lean module including its statements and axiom commands.
Attempts count ordered dispatch routes on the positive directed leaves.

| Operation | Fixed | Directed | Certified | Directed leaves | Attempts |
|---|---:|---:|---:|---:|---:|
| Circular queue bounds and updates | 164 | 180 | 519 | 2 | 2 |
| Reversal iteration | 216 | 531 | 362 | 4 | 4 |
| Next code through a reference | 485 | 413 | 748 | 1 | 1 |
| Offset through a method | 850 | 732 | 1,195 | 3 | 3 |
| Signed checksum updates | 721 | 701 | 1,144 | 12 | 18 |

The queue boundary covers the two lookup equations, tail and head
evaluations, increment and guarded decrement. The reverse proof
covers the selected physical step, new state, permutation, disjointness
and stitching. The reference and method contracts cover the write
and return. The checksum uses the standalone `Recurrence.hpp` and
the original list header. It proves the two numeric updates, their
effect and the successor recurrence. The preceding pointer operations
and a whole list traversal are outside this comparison.

A separate consumer states the common type explicitly. The audit
compares it by definitional equality and requires the operation's
law and source dependencies. Each arm rejects a replacement through
both an opaque forwarding proof and a wrong local instance. Other
checks include a changed operator, a false bound, zero capacity,
wrong wrap, unsafe narrowing and a concrete overflow. The reader
requires exact trace multiplicities, routes, arities and owners,
with a bound of 128 nodes. The [larger dispatch study](dispatch.md)
also covers nine queue leaves without a matched endpoint here.

## Spatial matching

The [spatial reader](b1_match.py) isolates each of three policies
for splitting and returning resources. The store examples exercise a
borrowed prefix and an owned pointee. Each requires the signed
assignment proof itself to infer the frame, independently of the
standalone extraction lemma. The other two use the actual
[list](../../tests/framework/guarded_pop.cpp) and
[owner](../../tests/framework/guarded_move.cpp) callers. The open
client comes before its concrete provider. The linked correctness
proof and an independent execution witness meet in the result module.
Only the latter path may use the concrete execution to obtain a
return value. The audit checks the proof dependencies of both paths.

| Site | Tokens per method | Ordered attempts | Bounded attempts |
|---|---:|---:|---:|
| Borrowed range | 491 | 17 | 17 |
| Owned pointee | 393 | 9 | 9 |
| List gate, result 39 | 1,802 | 10 | 10 |
| Owner gate, result 27 | 1,108 | 5 | 5 |

A planner trace records distinct resource origins even when two
demands are equal. The current path can shorten after the first
extraction. The controls exercise a stranded rigid demand, a repeated
linear resource, an unproved alias, a stale generation and a skipped
cycle followed by recovery. The scan interface has no planner attempt
counter. The reader checks observed recipes and does not reconstruct
proof terms from a claimed trace.

## Scope and reproduction

All 27 projected proofs passed with isolated generated module roots.
Named kernel checks covered 45 pure and 60 spatial module occurrences
and their report readers checked 133 and 240 axiom lines respectively.
Both guarded imports passed native write, readback and named checks.
The checksum used a prepared translation. The first queue compile
found a C++ directory named `tests` before the Lean support package.
Putting the prepared proof package first corrected the path.
Each proof used previously compiled prerequisites. This development
observation excludes full support construction, supervised timings,
and promotion. Equal attempt counts on the four positive spatial
cases give no evidence of an advantage for bounded search here.

For static checks from the repository root, use

```sh
v=verification/deterministic
for row in projection pure match resolver resolver_public
do
  python3 -IB -Werror "$v/test_b1_$row.py" -v
done
```

To inspect the projected inputs without starting a worker, choose
`b1_pure.runner` or `b1_match.assign`, then call
`base_slots(matrix)` and `support()`. For each slot value call
`recipe(folder, slot, support)` with a distinct absolute directory.
It returns the generated sources, literal import graph and source list.
Use the native recipe for each entry of `case["native"]`. Compile the
modules in `case["order"]` with the registered prerequisites, then
check the emitted modules with `leanchecker -v`. The `reports` hook
takes the case, slot, sources and actual output by module. The `prices`
hook charges the source templates, prior support, translations,
generated application, controls and tools once per slot. The planner
breakdown is a subdivision of one included source. Its tokens never
increase that sum. Object sizes, timing and source tokens measure
different things.

The [resolver](b1_resolver.md) uses 14 adjacent edges for pure
reasoning and 11 for spatial matching. The registered `produce` and
`check` hooks require a supervised, approved observation and an
independently authenticated envelope. Local hashes alone do not
establish that a command ran. Neither reader awards body credits or
chooses a default policy.
