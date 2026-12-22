# What the invocation workers could see

[availability.py](availability.py) reads two fixed development observations.
Use the first four cases of the earlier five-job report and the paired
ScopeCombined observation separately. The earlier Combined is never a
fallback. The two reports have different sources and observation times.
The independent operational checks and input classes in the original
reports stand as recorded.

From the checkout root, set E to the public development evidence directory.
The fourteen synthetic controls run independently of both reports.

```sh
p=verification/deterministic/invoke-audit
python3 -IB -W error "$p/test_availability.py" -v
python3 -IB -W error "$p/availability.py" "$E/invoke-audit-01/audit05.json" \
  "$E/b1-derived-01/graph01/combined.json" --details
```

Omit `--details` for the shorter report. Missing reports, changed pins,
different recorded arms, detached imports and unaccounted declarations
at the invocation sites stop the reader. It credits no automatic closures.
These data are supplementary to the original [graph checks](README.md).
The two reports describe eight workers and 47 distinct claim roles per
arm. Each registration in the detailed output carries its recorded origin
and source status. Only an unchanged owner with a full line review can
supply overlapping spans. Empty spans can also mean that the compiler did
not supply a source position. No new proof or command timing is produced.

| Worker | Visible project modules | Registrations | Representative predecessor names available in source and excluded by the claim checks |
|---|---:|---:|---|
| Award | 199 | 123 | None identified |
| Erase | 169 | 120 | None identified |
| Queue | 196 | 128 | None identified |
| InstallQueue | 212 | 134 | QueueTransitions.push, QueueAPI.certified and implementation |
| Unique | 223 | 140 | None identified |
| InstallUnique | 249 | 148 | OwnerBasic.giveUp |
| ScopeCombined | 214 | 139 | 16 including Combined.total, abChecked and transferMain |
| InstallScopeCombined | 281 | 148 | Same 16 |

Names in the table use file stems for orientation. The JSON gives fully
qualified names. Counts overlap. `legacy` flags an earlier solution or
literal present in the imported source, even though each claim excludes
it from its dependencies. It makes no assertion that the proof used it.
In particular, the prior Queue and Unique solutions appear in installation,
outside the original body workers. Unique also makes the move label
available although the recorded claims never reach it. A hook's presence
does not show which rules the elaborator tried.

The [original classifications](../applications/costs/invoke_spans.md)
and [AB supplement](../applications/costs/scope.md) locate work that
needs judgment. In the AB worker the three registrations from
[Compose](../../../tests/framework/invoke/Compose.lean) map to the
adapter at lines 26–108 and a hint at 109–112. The projection of those
same registrations into the installer does not imply two different
implementations.
For example, CircularView supplies the model and mutation laws,
PointerView supplies a store proof, and Compose registers a client tactic.
A proof span may be an independent view law. A short worker can still
import a task-specific generator. No rule earns shared status from this
inventory. The installation arguments, callback counts, command sites,
claims and audit owners stay separate.

The earlier snapshot predates edits to InvokeStore and QueueActions.
All six earlier workers expose the former. InstallQueue also exposes the
latter. Drift is marked explicitly and those sources receive no current
line assignments. Each detailed source entry gives the observed and local
hashes. Unmapped sources, externally prepared translations, third-party
dependencies, object freshness, first attempts, qualification of helpers
and downstream audits remain outside this partial review. Even matching
source bytes do not authenticate the compiled object. The reviewed list of
predecessors is deliberately incomplete. Every other exposure remains
unresolved. This reader cannot confer outcome 4 or release credit.

The [isolated AB test](../../../tests/framework/invoke/isolated/README.md#isolating-the-two-library-caller)
was added later. It removes all sixteen watched names from the open
worker. At installation the reverse selector is available again for the
dual-order providers. A dependency check still excludes it from the
installed claim. The older observations above retain their original
classification.

In the separate [provider check](../../../tests/framework/invoke/isolated/narrow.md)
the Queue installation no longer imports the old push or the two
assemblies and the Unique installation lacks `Owner.giveUp`. This uses the
original generated operations and caller objects. It changes the sibling
modules available during installation. Both links still check all eight
endpoints. Importing the old provider in either control fails the name
check even when the proof never refers to a previous solution. Move and
assignment retain their dependency on the lower-level release law.
