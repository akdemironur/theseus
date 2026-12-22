# Reusing a branch under the current declarations

The [two receipt proofs](receipts.md) compare recorded plan inputs
against the edited program. The plan accepts a substitution of
identifier and type pairs. That comparison alone cannot show whether
a referenced local was a reference or a value, or even whether the
statement still introduces a scope.

[BindingRead](../../../tests/framework/edits/BindingRead.lean) is an
opt-in module in the revalidation namespace. It takes a program, a
function key, an index and a list of paths to local declarations.
`sound` proves that a successful read identifies the unique definition,
its signature and parameters and the requested local binders in order.
It rejects a missing declaration and repeated identifiers among these
parameters and locals. `projected` derives the coarser substitution from
the actual slot. `matches` requires equality of the complete old and
current binder data, the actual substitution, the final argument, the
recorded substitution and the complete plan trace, including policy.

## Two checked edits

| Application | Current source checks | Retained proof | New work |
|---|---|---|---|
| [Count](../../../tests/framework/edits/BindingCount.lean) | Function 9, local `[0,0]`, enclosing block and loop, comparison and cursor step | Miss branch, bounds and cursor progression | Assignment and addition on a hit |
| [Reset](../../../tests/framework/edits/BindingReset.lean) | Function 4, local `[0,0,1,0,0]`, guard and null arm, selected operation, constructor, record and destructor positions | Null branch with seven slots and destructor event | Capture, delete saved pointer and assign in three slots |

The binder paths and enclosing statement constraints are written by
hand. Count covers one signed pointer iteration under `Ready`. The
initializer, loop condition and trailing statement are outside that
claim. Reset uses the selected constructor and method and requires
`inputs`. Its two indexed rules cover the current arms. Both edited
parents reopen a proper child proof and prove the changed sibling.
These checks do not infer arbitrary tactic dependencies or establish a
general scope analysis.

## What distinguishes the checks

* Changing just the local reference bit preserves Count's plan trace,
  coarse substitution and enclosing constructors. The full read differs.
* Replacing the loop body's block with a sequence preserves the trace
  and all requested binders. It fails the enclosing scope check.
* Moving the destructor to position 2 retains Reset's keyed reads,
  binders and body. The operation still needs its destructor at 1.
* The two valid enclosing Reset statement lists each fail when applied
  to the other program. These are mutations of the imported data.

[BindingAudit](../../../tests/framework/edits/BindingAudit.lean)
compares both endpoint types with the original receipt theorems. It
finds the decoded abstraction on the actual exchange edge, checks the
current precondition and requires the same evidence in the consuming
branch and the changed sibling. It blocks the old parents, original
branch replacements, receipt generation and decoding from the resulting
proofs. The binding checks themselves cannot call the resolver or
candidate selector. The conclusion still mentions fresh resolution.

For each proof the auditor also checks two mutations in the kernel.
Beta reduction of the retained application removes its identity.
Recomputing the same current proof at the exchange loses the shared
binding. Both changes preserve the proposition. Both fail the proof
structure check. Those failures concern evidence of reuse.

## Focused reproduction

Use the [receipt prerequisites](receipts.md) with `ReceiptProfiles`,
`ReceiptCount`, `ReceiptReset`, `ReuseCount`, `ReuseReset` and
`tests.framework.KernelDeps` on `LEAN_PATH`. Keep the matching
`Theseus.Framework.ProofRecall` installation. Set `nodes` to the
[export directory](../../../tests/framework/proofdata-export/README.md)
and `out` to a new absolute path. Keep the original DAG producers off
the consumer path. From the repository root use Bash.

~~~bash
set -eu
mkdir "$out" "$out/src" "$out/objects"
mods=(BindingRead BindingCount BindingReset BindingAudit)
for m in "${mods[@]}"; do
  cp "tests/framework/edits/$m.lean" "$out/src/"
done
for op in count reset; do
  cp "tests/framework/receipts/$op.json" "$nodes/$op.dag.json" "$out/src/"
done
export LEAN_NUM_THREADS=1 LEAN_PATH="$out/objects:$(lake env printenv LEAN_PATH)"
for m in "${mods[@]}"; do
  lean -j1 -DElab.async=false -R "$out/src" -o "$out/objects/$m.olean" "$out/src/$m.lean"
done
leanchecker -v "${mods[@]}"
~~~

The four modules used 1,161, 1,511, 2,422 and 2,249 lexical tokens in
that order. The two receipt files occupied 830 and 789 bytes and the
proof DAGs 10,048 and 46,255 bytes. Focused elaborations took 0.31,
2.24, 1.90 and 2.90 seconds with installed inputs. All four modules
replayed in 4.12 seconds together. The 23 axiom reports used only
the three standard assumptions. The [ranked comparison](../warm/ranked.md)
measured an earlier path. The [current comparison](../warm/bound.md) charges the declaration and scope check in all three arms.
