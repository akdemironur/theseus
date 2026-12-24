# Four ways to link the shifted pair

The [transport experiment](transport.md) uses the same imported operation
and [combined client](combined.md) in each arm. AB shifts the owner
destructor from function 1 to 15. BA shifts the counter update from
function 1 to 6. The program still calls the same operations in the same
order. [ShiftClients](../../../tests/framework/shift/ShiftClients.lean)
takes just the operation under test. Its other methods, both constructors,
lifetime proofs, inventory, frame and client remain fixed.

## What was reused

| Route | Standalone evidence | Evidence at the new binding |
|---|---|---|
| Prefix | Both standalone literal prefixes fail on their respective shifted executables. | [DirectA](../../../tests/framework/shift/DirectA.lean) rebuilds the guard and write. [DirectB](../../../tests/framework/shift/DirectB.lean) rebuilds deletion, teardown and retirement. The executable extends the selected aggregate under `Header.Linked`. [PrefixBinding.extend](../../../tests/framework/shift/PrefixBinding.lean) preserves both positions, the constant flag and every matching row. |
| Manual | [GeneralA.provider](../../../tests/framework/shift/GeneralA.lean) and [GeneralB.provider](../../../tests/framework/shift/GeneralB.lean) each discharge an original `source` instance. | The identical provider theorem takes the new definition with complete syntax, layout and support evidence. `target` discharges the manual binding. Both providers check execution directly in their program parameter. |
| Stable name | Same generalized providers and supporting resource laws. | [Stable](../../../tests/framework/shift/Stable.lean) selects both ends by origin, owner, signature and member. It compares canonical syntax, checks the encoding and decoding and supplies the native reads to `applyTarget`. Field `d1` becomes `d6` or `d33`. Neither program is replaced. |
| Transport | Unchanged `TransportSource.localA` and `localB`. | Checked shifts, region closure, the action on memory and the shared `Transport.method` carry the source judgments to the new sites. `Install.advanceBA` and `destroyAB` use the inverse to accept arbitrary supported target heaps. |

[ShiftRoutes](../../../tests/framework/shift/ShiftRoutes.lean) establishes
all eight `Owner.Client.Complete` judgments before any combined execution
witness enters the imports. [ShiftResults](../../../tests/framework/shift/ShiftResults.lean)
derives safety and both directions of the outcome and destructor word
equivalences. Every terminating walk returns 7 with entries at 11 then 6.
The resource proof keeps exactly 19 positions and the specified final
scope. Independent executions establish existence and exhibit allocation
and release at 7. The allocation projection is existential. No termination
premise is added.

[ShiftAudit](../../../tests/framework/shift/ShiftAudit.lean) checks both
local cut types by definitional equality. For each method it checks the
required proof dependencies and excludes the other mechanisms. The linked
proof must use that method and the open consumer. Observations require
adequacy, the linked proof and the witnesses. Generalized source theorems
are independent of combined programs by transitive term dependency.
Their files import the direct controls, so a separate compile of these
modules still pays for that material. Public consumer isolation is supplied
by the earlier [client builds](isolation.md).

The [negative controls](../../../tests/framework/shift/StableControls.lean)
edit in-memory definitions. A stale counter body retains the key and
signature but `d1` now belongs to OwnerCell. The first failed check is
`target member lookup or unsupported use`. Removing deletion preserves
the destructor key, signature, record binding and barrier. The first
failed comparison is `normalized body`. A second definition preserves the
first hit and fails uniqueness. The normalizer covers one nonvirtual,
non-reference field and the restricted syntax of `Shift.supports`.
There is no general C++ linking claim.

## Source cost for the two operations together

[The reader](route_costs.py) partitions 41 pinned Lean files by inclusive
physical line ranges and uses the project's comment stripper and lexical
tokenizer. It also reconstructs each line union through `effort`. These
are authored source tokens in a bounded comparison. They include declarations,
proofs and wrappers regardless of how much work elaboration performs.

| Route | Resource lemmas | Rebuilt or generalized proof | New binding and mapping | Application | Link and result | Added | With common |
|---|---:|---:|---:|---:|---:|---:|---:|
| Prefix | 1,549 | 1,920 | 851 | 43 | 54 | 4,417 | 31,357 |
| Manual | 1,549 | 2,998 | 478 | 163 | 54 | 5,242 | 32,182 |
| Stable name | 1,549 | 2,998 | 2,967 | 114 | 54 | 7,682 | 34,622 |
| Transport | 0 | 0 | 5,502 | 1,591 | 54 | 7,147 | 34,087 |

Transport adds 550 for the local source wrappers, 347 for the embedding,
3,768 for closure and 837 for the action and input conversions. These
sum to 5,502. Stable name spends 2,284 on the resolver and 683 on its
applications and target bindings. The common 26,940 includes both original
provider files (8,464), selection and common views (2,312), client and
installation (15,300), and witness and observations (864). This includes
the unshifted methods needed by the opposite order. Inverse A support
also serves the fixed observer. Proving the BA header link directly in the
observer adds seven common tokens and removes its dependency on the old
entry body. The per-route additions are unchanged.

The full file union has 75,409 tokens. The direct proof of `Holds.destroyStep`
adds 30 framework tokens to the earlier 75,379 without changing any
route's incremental cost. The union includes the eight framework
files (19,366), additional resumption and example proofs (5,235), local
cut examples (1,333), controls (2,477) and audit material (2,443). Shared
lines count once in this union. Common imports outside the listed sources,
native translation, the harness and build costs are outside this count.
The transport arm preserves the original proofs but costs 2,730 more
tokens than rebuilding for these two sites. Retain the prefix route
where that implementation effort is acceptable. The counts give no
timing advantage or general break-even point.

## Focused reproduction

From the checkout with the pinned Lake dependencies and the verified
[Both output](../packages/README.md), choose a new absolute external
directory `out`. The first two commands only inspect inputs.

```sh
d=verification/deterministic/pair
python3 -I -B "$d/route_costs.py"
bash "$d/routes.sh" --plan "$both" "$out"
bash "$d/routes.sh" "$both" "$out"
```

Alternatively use the generated pair as the first argument with the
current provider search path from [combined.md](combined.md) including
the audit helpers and `OwnerSingle`. The script checks inputs, names and
order, 104 axiom reports and 11 individual module acknowledgements.
Two auxiliary theorems in `Stable` also appear in `TransportBody`.
The audit reads both physical proof occurrences. `Stable` has no
`TransportBody` import in its own closure, so the separate module
replay checks its own declarations. Dropped, reordered and additional
occurrence reports or an omitted observation report fail the reader.

Development used individual module commands, the prepared Both objects
for the four client and audit modules, and one focused replay of the
eleven new modules. The audit took 18.54 s and the replay took 12.28 s
with one Lean thread. These observations cover the comparison harness,
with no per-arm execution timing or panel verdict.
