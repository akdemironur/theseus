# Public B1 closing stages

[Three closing stages](b1_modeclose.py) follow the
[generator admission](b1_modegate.md). The [resolver](b1_resolver.md)
reserves the commands in distinct directories. The order requires
all fixed checks before opening, every new check before the aggregate
and that aggregate before the individual roots. Dispatch requires
the entire approved catalog.

## Authority and job format

Use `dispatch(root, src, job, review, ctx, lo)` with an immutable absolute run root, authenticated source inventory, approved resolver entry, review digest and the start time of this stage. Inputs below are independently authenticated by the supervisor. Do not accept a directory listing or a submitter's choice of evidence. Maintain exclusive custody of objects, tools and stage files throughout. Never expose a future opening to an earlier command.

The return contains `material` and `commands`. Prepare only a new `root/job["output"]` and `tmp` subdirectory, the specified descendant paths and exact material. Each material entry gives either literal UTF-8 `text` or an absolute `copy` path, plus `sha256`. Use exclusive writes or regular file copies, never links. No generated aggregate object may exist before its compiler command. Run the command records serially and in full, in the indicated cwd and exact environment. Preserve stdout at `log` and the separately empty stderr stream at `stderr`. Each `commands.json` row extends the proposed command with `startNs endNs peakKiB userUs systemUs exit sha256` where the digest identifies stdout. All release and internal attempts, waits and failures remain subject to the external scheduler. The reader reconstructs success receipts only.

Write the object returned by `supervisor(root,src,job,review,ctx,lo,hi,grant)` to `receipt.json`. For a separately authenticated `before` containing `command startNs endNs exit sha256`, call `check(root,src,job,review,before,ctx,grant)`. There is no acceptance or new proof credit in a successful verdict. Only the first stage takes a grant. All identities use `b1_coverage.key` for structured data and SHA256 for actual bytes.

## Opening

Supply `ctx` with exactly `freeze`, the checked mode-freeze verdict, and `stages`. The latter maps each public mode name to its three authenticated stage stamps in profile order. The reader invokes only the existing mode validation and stability paths. It checks the complete fixed replay coverage and original material, detects overlapping or duplicate serial stamps and rebinds each case, graph and physical role.

Only after completing the approved search-path command and writing `commands.json`, issue `request(root,src,job,review,ctx,lo,until)` with a provisional upper time bound. The request digest commits to the actual fixed checks and command. Independently authenticate the disclosure as `{schema, request, issued, values}` where schema is `theseus.b1-modeclose/1/grant`, request is that digest, issued is strictly after the observed child completion and before the stage closes, and values is the authorized complete mapping. The requester receives no values. The supervisor guarantees issuance after request completion and records first disclosure, entropy source, exclusions and any abort. The reader validates the mapping through every profile's opening check. The checked `result.opened` is exactly the payload expected by `b1_modes`.

## Aggregate

Supply the same `freeze` verdict, all five stamps per mode in `stages`, the previous checked verdict in `opened` and the independent SDK digest in `sdk`. This digest equals `key(compiler_inputs(m))` using the registered mode module. The build authority must retain that exact input manifest under separate custody. It includes the ordered Lean roots, all object parts, IR and shared libraries, the prepared module and tool identities and both observer sources. The second and third stages require the same manifest and recheck it after inspection.

The stage prepares two disjoint aggregates. The first uses boundaries plus fixed cases. The second uses the additional cases alone. Each imports the exact union of external dependencies and one deterministic compatible whole representative, never a mixture of conflicting programs. Each has its own compiler, direct inventory, transitive closure, named declaration observer and individually acknowledged empty-environment replay. Individual campaign inputs retain their isolated observations. The two new aggregates do not change or replace either inherited manifest aggregate and do not certify every constituent as individually fresh.

## Individual roots

Add `aggregate`, the checked preceding verdict, and separately authenticated `roster` and `owners`. The roster fields are `schema review revision tree modes required` with schema `theseus.b1-modeclose/1/scope`. The review authority must derive the complete list from the release and register it outside the jobs. Each mode maps to the additional local root names, possibly empty. All terminal modules are already mandatory for **each** case. The union of reachable modules must exhaust that case. Within exact physical input identities, origins are retained when several cases can share a single replay. Identity includes the local root, module names, source and object digests, direct imports and declaration counts. The SDK is global and pinned.

The nonempty `required` list identifies every additional reviewed non-mode root by `{id, output, command, root, declarations}`. The job digest and output bind the producing route. Claims are exact nonempty declaration names in that closure. In the same order, `owners` supplies `{id, output, stamp, objects}` with an authenticated successful producer stamp and a previously reviewed map by Lean module. Its entries are `{path, sha256, project, source, sourceSha256, imports, constants}`. The output-relative object path and source must be direct regular files. The source is relative to the output unless `project` is true, when it is checked against the repository inventory. Include each reachable local module and no unrelated objects. Imports are the canonical sorted distinct direct import names, including the implicit prelude as recorded. The proof-owner readers must verify the mapping to original statements and commands before handing it over. Source aliases, missing registration or claims cannot be repaired with a partial list at the gate.

Each staged root gets its own Lean search path, local import inventory, complete closure report, per-slot observation and `leanchecker --fresh -v` acknowledgement. The new observer inventories the actual selected declaration names and every matching physical owner. It is separate from the replay and grants no kernel credit. A missing or aliased claimed name fails immediately. Retain unclaimed physical collisions for separate payload review. The current final reader blocks even incidental aliases until a suitable independent body checker can be bound. The implementation covers ordinary unsplit local objects and module names compatible with the registered case family. A missing external roster, unsigned authority, unsupported format or unsuccessful replay remains open.

## Development checks

```sh
python3 -IB -W error verification/deterministic/test_b1_modeclose.py -v
```

Eight synthetic groups cover the command and file inventory, case
counts, ownership, revisions, opening time, distinct roots, circular
imports, changed roles, physical aliases and exact acknowledgement.

The [observer](ModeInventory.lean) also read two real development
closures. We checked its output against direct object inventories,
the loaded paths from `scripts/ReplayInventory.lean --closure` and
the exact names from the axiom reports.

| Root and input | Modules loaded | Local declarations | Required names | Aliases |
|---|---:|---:|---:|---:|
| Audit, sum with argument 14 | 2,776 | 370 | 23 | 0 |
| Checks, composition edge 3 | 2,964 | 81 | 21 | 0 |

The sum check used a development overlay containing five separately
compiled lowering modules and links to the remaining local SDK.
This exercise checks name resolution. Full SDK admission and runtime
coverage remain separate, as does checking the bodies themselves.
