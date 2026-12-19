# Open integer writes into borrowed storage

Run from the repository root with the native CLI and Lean dependencies
built. This is an opt-in development campaign. The first line checks
the pinned Ephyra stream, 512 sampled tuples, 32 input classes, five
zero-based replays and the development fingerprints.

```sh
lake build theseus Theseus.Framework.Store Theseus.Library.Execution
python3 fuzz/borrowed.py --check
EPHYRA_SEED=489101 EPHYRA_TESTS=3 python3 fuzz/borrowed.py --boundaries
EPHYRA_SEED=489113 EPHYRA_TESTS=3 python3 fuzz/borrowed.py
EPHYRA_REPLAY=489101:0 EPHYRA_TESTS=0 python3 fuzz/borrowed.py --shrink
python3 fuzz/borrowed.py --edge 1 --shrink
```

The [driver](borrowed.py) reuses the five bounded integers from
[effect_clients](examples/effect_clients.rs). They select one of four
forms, a length in 1–4, one of two bases and endpoints, an initial
value in 0–4 and a source layout. The endpoint bit also changes
declaration order. The assignment uses a literal index, a parameter
index, an integer reference or two references to the same initialized
integer. Length one can make the endpoints coincide. Shape counts
distinguish input classes, including the singleton condition, even
when changing the length alone leaves source bytes unchanged. Count
distinct sources and header forms separately.

The initialized array contains five equal payloads and a sentinel 17.
The selected element is within the first five. The expected value is
the old payload plus eight or the unchanged payload on self-assignment.
All other elements and a separate local 29 must survive. The oracle
uses a list update and sum. Every expected exit and diagnostic fits
in the native exit status. The complete model result must be exactly
that singleton and four native builds must agree. Each directory
retains versions, inputs, prior and current import checks, commands,
budgets, generated Lean and elapsed times.

The open **statement** theorem is assisted. The template supplies the
location in the linked body, entry facts, frame and goal. The tactic
checks the actual operands and restores the frame at the write.
The alias case owns one cell. The control requests two copies of
an arbitrary frame and must stop at that same source site. A separate
witness proves the predicted linked outcome reachable. This campaign
does not count an open function or a verified client. Check the
generated audit for both required and forbidden dependencies.

Development on the spatial rules in `7e5018e` gave the following
results with one Lean thread, fuel 2000 and the default toolchain.
The times are elapsed seconds for the Body command during development
with other checks in progress.

| Inputs | Source pairs / classes / forms | Complete at 500k | Extra complete at 5M | Proofs / controls / witnesses | Native | Body range |
| --- | --- | --- | --- | --- | --- | --- |
| 489101 plus edges | 7 / 6 / 4 | 4 | 3 | 7 / 7 / 7 | 28 | 0.64–0.87 |
| 489113 | 3 / 3 / 2 | 2 | 1 | 3 / 3 / 3 | 12 | 0.66–0.85 |
| Edge 1 and reduction | 2 / 1 / 1 | 0 | 2 | 2 / 2 / 2 | 8 | 0.72–0.78 |

The three-argument case `(1,1,2,0,31)` first returned status 6 with
`incomplete nodes` and `ok 54`. Replaying and reducing layout 31 to
0 retained the cutoff and outcome. Both gave `complete` and `ok 54`
at five million nodes. The driver retries only a node cutoff with no
unexpected observation and keeps both reports. Other drivers keep
their strict initial budget. Shrinking follows the first typed
reduction at each step, preserves form, order, singleton class and
payload, and checks every candidate. Verify the failure stage in the
saved manifests before designating a reduced case as a reproducer.
