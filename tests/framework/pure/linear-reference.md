# Generated reference updates with checked intermediate bounds

[ScalarBounds.fits](ScalarBounds.lean) checks the signed range of the
first increment after `cpp_enter` and `cpp_step` on the imported function.
The first expression is `x+d`, where the full change is `k`. Two
`Pure.Linear.replay` proofs add the old lower bound to `0 ≤ d` and
the final upper bound to `d ≤ k`. Both are needed even when the rest of
the function later decrements the cell. Four explicit countermodels
exclude **every** certificate for the affected bound after deleting a
premise. The other three premises remain true in each countermodel.

The [opt-in script](../../../fuzz/linear_reference.py) uses the existing
[Ephyra reference generator](../../../fuzz/examples/proofs.rs), its
shrinker and the [scalar comparison](../../../fuzz/scalar_comparison.py).
It keeps that comparison's public type, open `cpp_client` invocation,
link, execution witness, controls and proof traversal. The assisted body
supplies the range step and finishes with `cpp_resume`. The original
single-invocation comparison retains its own selection and scores.

## Eligibility and observations

The five spellings in the four shapes use one initialized automatic
integer, passed by reference. Its lifetime encloses the call. The
function has no external access, allocation, exceptions or concurrency.
With `2 ≤ n ≤ 20` and `1 ≤ k ≤ 7`, intermediate values are between 2 and
27, including decrement after increment. The postfix form returns the
old value before its increment. The other forms return one less than the
new value. Initialization of the local result finishes before the
caller adds it to the updated cell. Thus the independently predicted
exit status is `2(n+k)−1`, from 5 to 53. All operations fit a signed
32-bit integer. There is no dependence on order of evaluation of the
two final reads. Only this one execution is tested natively. The proof
of the function is universally quantified over its signed input domain.

The caller and body see the program in separate directories. Neither
sees the other's object or the witness. The generic bounds module is
on the body path. The link combines the two proofs before the witness
is built. The audit checks imports, all generated declarations and
transitive use of both certificates by the implementation and link.
The caller must be independent of the certificates. The downstream
controls refute erroneous return, cell and unconditional increment
claims. The importer rejects stale source and changed declaration IDs.

## Focused use

From the repository root use the installed Lean project and native CLI.
Set `aux` to a module root outside the checkout and `out` to an unused
external directory. Use the locked Rust dependencies. The scripts take
the compiler names from the environment.

~~~bash
set -eu
export THESEUS="$PWD/.lake/build/bin/theseus" CXX=g++ CLANGXX=clang++-22
export LEAN_NUM_THREADS=1
cargo build --offline --locked --manifest-path fuzz/Cargo.toml --example proofs
fuzz/target/debug/examples/proofs check reference
python3 -IB -W error fuzz/test_linear_reference.py
mkdir -p "$aux/tests/framework/pure"
lake env lean -j1 -R . -o "$aux/tests/framework/pure/ScalarBounds.olean" \
  tests/framework/pure/ScalarBounds.lean
EPHYRA_SEED=122107 EPHYRA_TESTS=1 python3 -B -W error fuzz/linear_reference.py "$aux" "$out"
python3 -IB -W error fuzz/check_linear_reference.py "$out"
python3 -IB -W error fuzz/test_linear_reference.py --record "$out"
~~~

To select another point, use `EPHYRA_REPLAY=122107:1 EPHYRA_TESTS=0`
on the generation command and choose another output path. Append
`--boundaries` for the two existing edge cases. The reader regenerates
the coordinates, public claims and proof text, checks paths and
acknowledgements and reads compiler and native observations. It assumes
the supplied module root was built from the stated bounds source and
the same installed project. It supplies no independent kernel verdict.

## Development observations

The deterministic tests enumerate all 532 triples for source and proof
generation. A 32-draw sample at seed 122107 covered four shapes and 32
distinct sources. The first draw of each shape and both fixed edges
gave the following focused results.

| Coordinate | Shape | Initial | Increment | Fixed, complete exploration and all four compiler observations |
|---|---:|---:|---:|---:|
| 122107:0 | 0 | 6 | 2 | 15 |
| 122107:1 | 3 | 5 | 6 | 21 |
| 122107:2 | 2 | 18 | 7 | 49 |
| 122107:4 | 1 | 15 | 3 | 35 |
| edge-0 | 1 | 2 | 1 | 5 |
| edge-1 | 3 | 20 | 7 | 53 |

Each case produced 11 assumption reports and eight named kernel
acknowledgements. GCC and Clang ran at O0 and O2 with C++20.
For the first edge, replacing the body steps with `cpp_verify` alone
still proved the same statement. The dependency audit rejected the
absence of `ScalarBounds.fits`. Fourteen in-memory receipt mutations
also failed in each of the four recorded jobs. These observations
establish coverage of the indicated expressions only. They do not
measure speed, ease of use, transfer or whole-panel impact.
