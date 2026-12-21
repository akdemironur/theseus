# Amortized slot accounting for MiniVector

[Potential](../../Theseus/Framework/Potential.lean) records the start
and finish models, response, actual spent slots and allowance of one
operation. A path requires matching endpoints. Induction proves that
the total spent plus the final potential is bounded by the allowance
plus the starting potential. The result gives no extra room for
executing an operation.

[MiniPotential](../../tests/framework/Potential.lean) uses the public
size and capacity and a separate closed state. The potential is zero
on closing. At size `n` and capacity `k` it is

```text
3 a max(0, 2 n − k) + b n
```

The search enumerates `a` and `b` from zero through eight in
lexicographic order. Its predicate requires `3 a ≥ 9` and `b ≥ 2`.
[PotentialBounds](../../tests/framework/PotentialBounds.lean)
proves this criterion necessary and sufficient for every quote in this
family. A successful push when size and capacity are both two forces
the first bound. Destruction at size one and capacity two forces the
second. Thus the selected pair (3, 2) is componentwise least even
among unbounded natural coefficients in this family. The manual
control uses the same arithmetic proof with explicit coefficients.

The five rule adapters for grow, push, reserve, relocation and destruction
preserve the original indexed post and its history while proving the exact
slot increment, response and resulting dimensions. An exceptional response
requires the actual error block and exception identity. Each adapter
keeps the original room and source obligations. Released slots still count.
The charge for a successful reallocation includes any initial spare
capacity and any shortfall from doubling. Clipping to the public maximum
invalidates a uniform 46-slot push allowance. The rejected copy below
cannot be charged 33 with any potential on the same unchanged model.

| Projected operation in [vector.cpp](../../examples/library/vector.cpp) | Response | Slots |
| --- | --- | ---: |
| First push | Done | 26 |
| Second push | Done | 35 |
| Reserve by copy | Raised 72 | 34 |
| Reserve by movement | Raised 71 | 23 |
| Aliasing push | Done | 44 |
| Reserve by movement | Done | 43 |
| No-op reserve | Done | 2 |
| Destroy vector | Closed | 8 |

The eight-call projection spends 215 slots against an allowance of 224.
The sample is written from the actual caller input. The original client
verification and reachability proof supply the result 42 independently.
The table excludes reads, handlers, budget changes and cleanup of other
locals. There is no theorem extracting the entire table directly from
an arbitrary execution trace. A negative test splices two individually
paid calls with incompatible endpoints.

## Focused reproduction

Start with the pinned project dependencies for the Mini client, grow
rules and witness. Choose an unused absolute directory `d`.

```sh
set -eu
export LEAN_NUM_THREADS=1
mkdir -p "$d/tests/framework" .lake/build/lib/lean/Theseus/Framework
lake env lean -j1 -R . -o .lake/build/lib/lean/Theseus/Framework/Potential.olean \
  Theseus/Framework/Potential.lean
lake env lean -j1 -R . -o "$d/tests/framework/KernelDeps.olean" tests/framework/KernelDeps.lean
export LEAN_PATH="$d"
set -- Potential PotentialBounds PotentialAudit
for m in "$@"
do
  lake env lean -j1 -R tests/framework -o "$d/$m.olean" "tests/framework/$m.lean"
done
lake env leanchecker -v Theseus.Framework.Potential "$@"
```

[PotentialAudit](../../tests/framework/PotentialAudit.lean) checks 12
transitive dependency conditions. All 21 named reports passed. The
one-thread module check acknowledged four modules in 3.78 s on the
development objects. No performance preference follows from that time.
