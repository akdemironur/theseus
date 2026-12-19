# Changed-header growth proof replay

Run from a built checkout with the same Lean toolchain and Theseus CLI as
the ordinary Mini campaign. This is an explicit opt-in test. Each positive
case rebuilds the transitive proof dependencies affected by a fresh
translation, so even one draw takes substantially longer than a caller test.

```sh
EPHYRA_TESTS=1 EPHYRA_SEED=470241 python3 -u fuzz/growth_body.py --control
EPHYRA_TESTS=1 EPHYRA_SEED=470243 EPHYRA_REPLAY=470241:0 python3 -u fuzz/growth_body.py --control
python3 -u fuzz/growth_body.py --edge 3
```

The pinned Mini generator supplies a shape and two values in 0 through 63.
It controls failure position, source alias, capacities and extra reserve
calls. Its existing model predicts the answer and an inventory indexed by
acquisition order. The caller checks caught codes, destruction counts,
addresses, capacities and values. The return is at most 252. Objects are
live on each use, growth finishes copying the aliased value before
assignment, charges are set before the two caught failures and no prior
borrow is read after successful transfer.

Only the selected method is reindented. Local and formal names are renamed
together. Odd shapes add braces around the optional append. An unrelated
fresh inline function changes the declaration digest as well. This test
preserves the other methods' locations because some existing callee proofs
depend on them. The two branch spellings can normalize to the same block
shape. The generated clients vary independently of the universal body proof.

For each case the driver prints a directory containing a CLI copy, version
and input records, source, translations, rebuilt modules, commands, timings
and diagnostics. It checks rejection of stale header and linked program
translations, regeneration, read-only equality, input digests and changed
embedded terms. It compares fixed execution, full allocation trace, complete
coalesced search and four GCC and Clang observations at -O0 and -O2. An
incomplete search fails this comparison. These bounded checks are separate
from the proof.

The isolated Lean path exposes unaffected imports only. All Theseus modules
depending transitively on the edited header are re-elaborated from source.
The generated linkage and growth theorem use no native or bounded observation.
A separate audit checks the axiom allowlist, dependencies and absence of
predecessor modules. This checks the open method against a new program.
The original `fuzz/proof_campaign.py mini` separately tests entire callers.

`--control` changes the increment to two. It requires the fresh translation
to reach the literal evaluation proof and fail there. No native run is used
for a method outside the original contract. Keep failed directories and
replay the draw before reducing it. The shared `mini` shrinker accepts
`shape n k` via `fuzz/target/debug/examples/proofs shrink mini`. Preserve
the tested branch, alias, derivation and rejection stage when reducing.
