# Exporting the local plan proof

The exporter reads the **version 1** buffers from the public
[editor experiment](../../../verification/deterministic/editor/README.md).
Set `live` to its completed snapshot directory and `fresh` to the
maintenance input release used there. Keep the recorded dependency paths
and pinned installation available. Set `codec` to the Lean search root
containing `Theseus/Framework/ProofData.olean`, with the other installed
Theseus modules available at that same root. Choose two new absolute
directories `old` and `out` outside the checkout.

```sh
python3 -I -B tests/framework/proofdata-export/prior.py "$live" "$fresh" "$old"
python3 -I -B tests/framework/proofdata-export/export.py "$old" "$codec" "$out"
```

The first command reconstructs the expected parent sources using the
repository snapshot recipe. It compares their bytes against version 1,
checks the native buffers and original diagnostic records, verifies the
literal receipts and prerequisite identities, then compiles the two exact
parents separately in new directories. The output contains the sources,
prior objects, axiom lists and original input identifiers. Acceptance comes
from this compilation and the kernel checks. The live editor supplied the
texts only. No scripts or Lean objects come from decoded proof data.
The prerequisite object directory is a trusted local development build.

The second command prefixes one import per inspection of an accepted
parent. Its structural restriction is two enclosing lambdas followed by
one local plan binding. There can be no other local checked plan inside
the surrounding types, proof or continuation. The binder name is display
information. The binding must have exactly the previous law, world,
argument and receipt. The occurrence must be supplied as the old proof
argument to `Plan.Checked.exchange`. Both present parents yield path
`lambda.body / lambda.body / let.value`.

The local expression mentions outer argument 1 in de Bruijn notation.
It does not use the nearer ready or support argument 0. Removing that
binder must be reversible by lifting indices. The only local constants
eligible for expansion are monomorphic proof auxiliaries owned by the
original parent. The checked expression must be free of both parents,
edited programs, changed branch proofs, revalidation and admissions.
The kernel checks the original proof, local abstraction, inlined
auxiliaries and decoded result. The export excludes editor state and all
parent-module dependencies.

| Artifact | Type under its namespace | Original declaration |
| --- | --- | --- |
| `count.dag.json` | `∀ a : Args, Plan.Checked law (world a Pair.a) (prior a)` | `Count.Replay.exchanged` |
| `reset.dag.json` | `∀ a : Args, Plan.Checked law (world a Pair.b) (prior a)` | `OwnerReset.Replay.exchanged` |

Each artifact is the original proof expression closed over the used
argument, encoded with `ProofData`. No standalone proof declaration is
created. Count requires no local expansion. Reset inlines four arithmetic
proof auxiliaries. The summary in `export.json` records scopes, binding
paths, direct dependencies, required primitives, lengths and identifiers.
The controls reject an edited world and three type-correct variations
of the old proof with a duplicate candidate, an extra captured premise
or an unused candidate.

These files are candidates. The current elaborator must still check their
application at the actual binders and establish all current matches,
resolve the new sibling and check the enclosing declaration. The exporter
does not measure reuse savings or demonstrate release acceptance. Create
new prior proofs within each measured trial.
