# Range verification

Run `python3 tests/framework_range.py` after a build for the deterministic
two-pass example. It covers an empty or nonempty valid slice of any length
up to 2147483647 and consumes exactly three private slots. The first pass
clears the cells backwards. Both branches implement a decrement. The second
pass reads and increments each cleared cell. The two mathematical
[annotations](../tests/framework/Paint.lean) fix the contents in terms of
the part remaining, so the generated guard and access VCs use the same
bound. The proof consumes the native import of
[paint.cpp](../tests/framework/paint.cpp).

`cpp_range_report` emits JSON for each open goal. Dropping the upper bound
from the first invariant leaves the signed subtraction check and an
obligation that the current index lies in the remaining range. In particular
the argument to the access rule includes the translated assignment's
location and the path assumptions. Restoring `k ≤ xs.length` supplies the
missing length bound. The test also cuts the private slot budget by one and
then leaves the negative branch unproved. These are failed proof attempts.
A separate [counterexample](../tests/framework/RangeControl.lean) refutes
preservation of an unchanged range at the clearing step on `[7]`.

The generated comparison is opt-in.

```sh
EPHYRA_SEED=391021 EPHYRA_TESTS=1 python3 fuzz/range_proofs.py
EPHYRA_REPLAY=391021:0 EPHYRA_TESTS=0 python3 fuzz/range_proofs.py --shrink
EPHYRA_SEED=391033 EPHYRA_TESTS=1 python3 fuzz/range_proofs.py --boundaries
```

Each Ephyra draw from the existing subrange generator produces two new
translation units. One uses the reversal algorithm and one uses the two
paint traversals. Draws vary spelling, preceding declarations, nested
scopes, exception barrier, update syntax and one or two calls. Both
programs operate on zero to four cells between two independent sentinels.
The host oracle records every expected array after each operation.
The C++ client returns a weighted checksum of all observed cells modulo
251. At most two observations of six initialized integers between 0 and
241 contribute, so intermediate products and sums fit signed int.
The checksum can collide. The unbounded body proof establishes the full
list postcondition independently.

The output directory printed at startup contains a manifest of draws and
a record for each generated source, prediction, import, execution, proof
and audit. All four native runs and the fixed and complete Theseus
observations must match the oracle. A plain search that exhausts its
500000 nodes remains in the record. Its follow-up uses coalescing at the
same budget. The proof scripts are the two published assisted examples,
with the translation name and selected function key supplied by the
generator. Execution witnesses, false-result refutations and audits are
compiled separately. These witnesses establish reachability for the
finite clients. They provide no open-client verification credit.

`--shrink` replays the synthetic missing-bound control on the first paint
proof and repeats its positive proof and negative checks while reducing
the payload and length. It preserves zero, one or at least two iterations,
the body shape, the affected branch and both sentinels. The original and
each reduction remain separate in the log.

## Development measurements

Seed 391033 with one draw plus boundaries passed 12 assisted body proofs,
12 witnesses and 48 native runs on 12 sources in 10 structural classes.
Two plain searches completed. Ten exhausted nodes before the complete
coalesced runs. Replay 391021:0 exercised both templates and the synthetic
invariant control. Reduction from (5,184,3) through (5,184,2) to (5,0,2)
kept the residual and the repaired proof. On the integrated engine at
`66a467b`, two fresh draws at 391049 passed four assisted proofs, four
witnesses and 16 native runs in four classes. All four plain searches
exhausted nodes and the coalesced runs completed. The driver does not
claim a new open client proof.

## Application checks

Run `python3 fuzz/range_clients.py --fixture` to check two overlapping
calls, the independent frozen open type adapter, and the missing,
ambiguous and wrong-answer controls. This deterministic test imports
the original reverse definition with a separately authored main.

For typed draws use the same locked generator as the body campaign.

```sh
EPHYRA_SEED=491221 EPHYRA_TESTS=1 python3 fuzz/range_clients.py
EPHYRA_SEED=491245 EPHYRA_TESTS=1 python3 fuzz/range_clients.py
EPHYRA_SEED=491257 EPHYRA_TESTS=1 python3 fuzz/range_clients.py
```

Each input exercises a reverse and a two-pass contract, with one or two
calls. The new caller checks a suffix sentinel after each operation
and reads a retained integer and an array element on return. The
caller proof is checked with the public contract before loading the
body. The driver audits the link, exact result and separate reachability
proof. The body remains assisted. Generated variants of this caller
count as one client structure.

Seeds 491221, 491245 and 491257 each passed both generated clients.
After adding an explicit check of the common invocation, the overlapping
case and fresh seed 491263 also passed. For 491257 and 491263 the reverse
case completed directly and the two-pass case returned a node cutoff
before completing with coalescing. Each seed also checked eight native
runs, two assisted implementations and two witnesses. These are
development results outside the frozen task denominator.

For the byte-identical comparison use `python3 -B fuzz/range_clients.py --frozen`. The [selector](comparison_cases.py) regenerates the launch draws, checks all 20 reverse rows against the [manifest](../verification/draws.tsv) before proof search and retains repeated shapes. Use `--frozen --point 20261218:0` for one original case, or `--direct` with an explicit Ephyra seed and count for additional samples. These options keep the launch search budget of ten million nodes and the 500-step execution witness. They prove both the symbolic body and the linked finite-prefix judgment, check the caller with `cpp_client` and replay all generated positive modules. Only the caller qualifies as automatic. The caller does not import the implementation, generator, proof of domain membership or execution witness. The witness refutes the wrong result. Every definition in the fresh program has a key distinct from the wrong callee. Stale inputs and missing, duplicate or wrong public contracts are extra controls on the first draw.
