# Borrowed storage, owners, histories and arrays

[The driver](selected_clients.py) reuses eight development paths on
the byte-identical [launch inputs](../verification/draws.tsv).
It preserves the original capacities, operation order and names, including
the unrenamed history scripts. The history driver also calculates a bound on
private slot demand. This derived fact is checked outside the oracle hash.

Run from a built checkout with the compiler and Theseus environment in
[the campaign guide](README.md). Each command prints its evidence path.
The first two commands exercise one new sample per family.

```sh
EPHYRA_SEED=71025301 EPHYRA_TESTS=1 python3 -B fuzz/selected_clients.py --direct
python3 -B fuzz/selected_report.py "$sample"
python3 -B fuzz/selected_clients.py --frozen
python3 -B fuzz/selected_report.py --complete "$all"
```

Use positional family names for a subset, or add
`--point 20261218:0` to `--frozen`. Omit `--complete` for subsets.
Keep each evidence directory unchanged. The [validator](selected_report.py)
regenerates the inputs, performs new native imports, compares generated
Lean, checks the public invocations, budgets, proof and witness audits,
execution observations, controls and replay commands. Each successful
driver case runs the kernel checker over all its positive modules.

| Cases | Caller classification | Supplied proof work |
| --- | --- | --- |
| Queue, Ring | Contract only | Public methods and borrowed storage laws |
| Unique, List | Contract only | Public owner and chain interfaces |
| History | Contract only | Public history operations and the charged series adapter |
| Mini | Assisted | Explicit recovery reasoning |
| Dynamic | Assisted | [Projection](DynamicArguments.lean), slice premises and resource release |
| RefArray | Assisted | [Projection](BorrowArguments.lean), selection, alias and construction premises |

The assisted arrays reuse the original public caller lemmas and the
[driver](array_clients.py) supplies their premises. Count all this code
as application work. Caller proofs carry no credit for proving the
implementation. Controls run at the frequency recorded by each driver,
including the first draw of each history seed. Coalesced exploration
has a separate flag even when it finishes. All cases require an
independent execution witness.

### Rechecking control counts

The earlier reader trusted the stored list length for several families.
Adding or dropping a recorded refutation could change that count. For
Mini and History it accepted an unrelated failed proof with exit status
one. The revised reader reconstructs the required names, negative Lean
input and exact expected error, reason and goal. It also repeats freshness
probes in a temporary directory. An audited refutation inside a proof
counts once. Additional stale-import checks on the arrays do not change
the comparison denominator.

Run `python3 -B tests/framework_campaign.py` for the fast controls.
Seventeen altered records from the development comparison passed the
old reader and failed the new one. Rechecking all 157 original ledgers
preserved 172 controls, including 20 Queue, 20 Ring, 18 History, 12 Mini,
42 Dynamic and 60 RefArray. Unique and List contribute no negative probes
to this count. These are part of the 466 framework controls, separate
from the 213 in the original campaigns.
