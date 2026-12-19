# Open array destruction

The optional [disposal driver](disposal.py) checks the one-field owner
from [the pointer-method checks](../tests/framework/PointerMethods.lean).
It uses the Ephyra `dynamic` tuple generator with a separate renderer and
oracle. This extension earns no credit in either the frozen comparison
or the transfer trials.

Build the [ordinary prerequisites](../docs/FrameworkAcceptance.md) and
the locked proof generator, then run from the repository root.

```sh
cargo build --locked --manifest-path fuzz/Cargo.toml --example proofs
python3 -B fuzz/disposal.py --check
EPHYRA_SEED=84025201 EPHYRA_TESTS=2 python3 -B fuzz/disposal.py --boundaries
EPHYRA_REPLAY=84025201:1 EPHYRA_SEED=84025203 EPHYRA_TESTS=1 python3 -B fuzz/disposal.py
```

The first printed path contains the exact inputs, CLI, versions, command
logs, translations and per-case Lean modules. For a single replay set
`EPHYRA_TESTS=0` with `EPHYRA_REPLAY` and omit `--boundaries`. The
generator check exercises all twelve source styles, replay and shrinking.
Shrinking keeps the source style and the empty, singleton or larger
length class. The driver retains a failed case and exits unsuccessfully.

Each draw chooses a length from zero through five and an initial integer
from zero through 240. The successfully allocated `int[]` holds successive
integers. For a nonempty array the program observes the element at the
style number modulo the length. For length zero it returns the untouched
initial integer plus six. All expected returns fit one byte. The program
exits the owner's block normally or by return. Source styles also move the
destructor and optionally insert another declaration before its owner.

For each variant the driver checks the fixed execution and the complete
coalesced result set. It requires one acquisition, release of that same
block with matching length and array policy, and zero remaining live
allocations. GCC and Clang at `-O0` and `-O2` independently check the
return value. Native checks assume allocation succeeds. They do not
inspect allocator events.

## Proof scope

The importer checks both a standalone header and a linked translation,
including stale-copy rejections. The same assisted proof selects the
member and destructor from the imported header for every variant.
`Campaign.dispose` proves the destruction path and exact expiry for
arbitrary linked programs, owner locations, nullable base pointers and
array lengths under the live owner, deletion eligibility and room
hypotheses. `Campaign.retire` adds the Iris rule with a batch covering
the retiring blocks. It consumes those tickets, preserves other old
blocks and reports exactly one entry in the destructor word.
`Campaign.applied` specializes that rule to the imported program.

The negative proof supplies scalar eligibility for an array deletion.
It must fail at the selected deletion expression with the missing array
premise. `Campaign.disjoint` proves the two policies incompatible for a
nonnull block. Null admits both premises. No mismatched deletion is
executed.

Two further controls test nonnull allocations, including zero-length
arrays. `MissingOwner` drops only the dynamic array owner key from
the batch and leaves `Covers` unsolved. The proof `missingOwner` derives
a contradiction from the omitted key and the valid allocation.
`OmittedRelease` drops the array from the claimed retirement set.
That claim would preserve the array as an unrelated block. The proof
`omittedRelease` uses the imported destructor effect to show the
same entry is absent. The driver checks the Lean goals and the clean
reader also compares the control and audit sources.

The concrete main has a separate reachability witness. This campaign
does not give a universal proof of main or automatic client credit.
`Audit` checks dependency paths to [the physical rule](../Theseus/Framework/Disposal.lean)
and [ticket retirement](../Theseus/Framework/Expired.lean), separates
the witness from the open theorem and checks eight axiom reports. Each
case replays all six positive modules with `leanchecker`.
