# Transfer and recovery through the OwnerCell contract

[OwnerPublic](../../../tests/framework/clients/OwnerPublic.lean)
distinguishes one handle passed twice from two different handles. The
distinct call transfers the live allocation and the integer only when
the source holds one and the receiver is empty. A failed call preserves
both holdings. An aliased call needs one resource, returns false and
preserves prior blocks. The read loan returns an integer and a linear
obligation to plug the current value back into its owner.

| Imported client | Calls after initialization | Result | Final slots | Destructor entry roots |
|---|---|---:|---:|---|
| transfer | Send, observe null, read receiver | 12 | 15 | 6, 1 |
| recover | Refusal, clear, retry, replace, read receiver | 18 | 26 | 14, 6, 1 |

The slots include null and spent indices. No live allocation remains.
The first recovery event belongs to the temporary inside reset. The
clear path spends seven indices. Installing the replacement after its
argument allocation spends two. The second reset must handle the
allocation on either side of receiver evaluation. The callee rules
carry arbitrary frames, histories and ordinary continuations.

[OwnerClient](../../../tests/framework/clients/OwnerClient.lean),
[OwnerLifetime](../../../tests/framework/clients/OwnerLifetime.lean) and
[OwnerRecovery](../../../tests/framework/clients/OwnerRecovery.lean)
use the public contracts. [OwnerTransfer](../../../tests/framework/clients/OwnerTransfer.lean)
checks the field and reference parameter of the actual method, including
short-circuit behavior and both operand orders. The provider also uses
the selected destructor and reset effects.
[OwnerSingle](../../../tests/framework/clients/OwnerSingle.lean)
links the two standalone executables.
[OwnerBindings](../../../tests/framework/clients/OwnerBindings.lean)
adds the transfer branch checks for the combined imports. The stale field and parameter pair fails in AB.
The combined branch alone establishes no claim about the rest of that
client.

[OwnerInstall](../../../tests/framework/clients/OwnerInstall.lean)
and [OwnerComplete](../../../tests/framework/clients/OwnerComplete.lean)
discharge setup, scope and cleanup with the concrete methods. The
universal proofs use the WP and its observable postcondition.
[OwnerResults](../../../tests/framework/clients/OwnerResults.lean)
combines these with independent witnesses to characterize every
terminating result and ordered history. The 512-step execution witness
establishes existence. The proof makes no universal termination claim.
Controls reject a swapped or omitted temporary and an unreplaced value.
[OwnerDeps](../../../tests/framework/clients/OwnerDeps.lean) checks the
required and excluded transitive proof dependencies.

## Focused development commands

Use the [same pair and source objects](transport.md) and
[edit proof directory](reuse.md) as for the fixed edits. Set `ref`,
`proofs` and `reuse` to those absolute paths. Start with an unused
absolute output path `d`. Only the standalone public contract and
project dependencies are on the open clients' search path.

```sh
set -eu
export LEAN_NUM_THREADS=1
mkdir "$d" "$d/public" "$d/reach"
sha256sum --quiet -c "$proofs/consumers.sha256" "$proofs/objects.sha256" "$reuse/checked.sha256"
src=tests/framework/clients
check_owner() {
  lake env lean -j1 -R "$src" -o "$1/$2.olean" "$src/$2.lean"
}
export LEAN_PATH="$d/public"
for m in OwnerPublic OwnerClient OwnerLifetime OwnerRecovery
do
  check_owner "$d/public" "$m"
done
export LEAN_PATH="$ref/oleans"
check_owner "$d/reach" OwnerWitness
export LEAN_PATH="$d/public:$d/reach:$d:$proofs/objects:$ref/oleans:$reuse/objects"
set -- OwnerTransfer OwnerProvider OwnerSingle OwnerBindings OwnerInstall OwnerComplete \
  OwnerSafety OwnerResults OwnerDeps
for m in "$@"
do
  check_owner "$d" "$m"
done
lake env leanchecker -v OwnerPublic OwnerClient OwnerLifetime OwnerRecovery OwnerWitness "$@"
```

All 67 named axiom reports used the allowed set. The one-thread module
checker originally acknowledged 13 modules in 13.02 seconds. After
separating the single-library bindings the same command selects 14
modules. The [package checks](isolation.md) verify the reduced imports. Both the transfer and recovery sequences are handwritten
consumer proofs. These checks measure no automation rate.
