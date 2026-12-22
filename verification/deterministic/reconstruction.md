# Delayed reconstruction of indexed calls and traversals

[Reconstruction.lean](../../Theseus/Framework/Reconstruction.lean) adds
a script over the [inspection primitives](inspect.md). Use the same
preorder for an extraction, an indexed call or a traversal. For example,
with `ha : a` and `hb : b` the following closes `a ∧ b`.

```lean
cpp_reconstruct against (a ∧ b)
| [] 2 => constructor
| [0] "left" by_hand
| [1] 0 "right" => exact hb
exact ha
```

Replace `cpp_reconstruct against (a ∧ b)` with `cpp_recipe?` to
inspect the three steps without running their tactic bodies. The outline
checks preorder, child counts, truncation, extra instructions and a limit
of 256 nodes. Each explicit instruction counts as one node even when a
tactic block contains several proof steps. A manual leaf counts as one.
In the preview the original goal remains open.

Reconstruction checks the supplied proposition against the current target
by definitional equality. It assigns occurrence paths relative to the
current declaration, optionally checks the VC route at each path and
checks the child count after each tactic. The inspector requires a new
goal for every unresolved child in the actual proof. An action cannot
drop children or assign other open goals. Only the designated manual
leaves can remain. Lean still requires proofs for all of them.
The script stores tactic syntax, with no saved metavariable assignments
or trusted result. It makes no attempt to identify an arbitrary tactic's
hidden inputs across source edits.

[Controls](../../tests/framework/plan/RecipeControls.lean) cover a changed
proposition, shuffled paths, wrong labels, absent and truncated instructions,
false child counts and ill-typed discharges. The rollback test catches an
exception directly and checks the previous goals, tag, target and assignment.
The [range tests](../../tests/framework/plan/RecipeSpatial.lean) change
the generation and attempt to drop the live frame after successful selection.
The correct proof is then applied on that same goal. The pointee write leaves
restoration of the updated asset to the user.

## Discovering repeated leaves

Use [DischargePlan](../../Theseus/Framework/DischargePlan.lean) for an
entry with one child followed by a variable number of similar goals.

~~~lean
example (a b : Prop) (ha : a) (hb : b) : True → a ∧ b := by
  cpp_discharge? against (True → a ∧ b)
  | intro _
  | constructor
  | assumption
~~~

The command discovers the branch count and ordered tags, then checks
the generated script and prints it. The question mark selects printing.
Both forms require a closed proof. They run the first two tactics during
discovery and again during reconstruction. The [guarded clients](../../tests/framework/plan/returned/README.md)
exercise three and four checked splits and compile the displayed scripts.

## Matched judgments

The [audit](../../tests/framework/plan/RecipeAudit.lean) checks seven
kernel type equalities against the eager declarations. Each new proof
has to reach the original laws without using the earlier result.
For the [object scan](../../tests/framework/plan/RecipeScan.lean) this
includes the call's entry and return, exact slot count and entire loan.
The [list traversal](../../tests/framework/plan/RecipeDrain.lean)
covers live and destroying phases with a tombstone for every member.
The public clear operation checks the live invocation and exact effect.

| Target | Plan nodes | Eager body | Planned body | Distinct planned | Depth | Binder depth |
|---|---|---|---|---|---|---|
| Prefix write | 3 | 151 | 2,183 | 456 | 42 | 21 |
| Pointee write | 3 | 91 | 3,423 | 423 | 42 | 17 |
| Restore range | 3 | 31 | 843 | 145 | 27 | 6 |
| Lend range | 2 | 31 | 909 | 149 | 24 | 6 |
| Scan invocation | 5 | 11,712 | 11,712 | 1,974 | 79 | 37 |
| Drain traversal | 4 | 15,529 | 15,529 | 2,532 | 76 | 40 |
| Clear invocation | 6 | 14,279 | 14,279 | 2,784 | 85 | 43 |

Body columns count expanded expression occurrences with the
[existing observer](stress/README.md). The four eager spatial roots
are short calls to generic `Routes` proofs. Including those four bodies
and `direct` once brings their 304 nodes to 7,234. The planned versions
inline selection and total 7,358. Both rely on common imported laws.
All three loop comparisons give equal counts. The planned spatial,
scan and drain objects occupy 43,808, 98,768 and 191,096 bytes respectively.
These are whole modules. The comparison gives no reason to switch the
default for proof compression. It does not establish paired time savings.

## Focused commands

With the project imports, `Theseus.Framework.Inspect` and the listed
test prerequisites already available on the module path, build
`Theseus.Framework.Reconstruction` into the project library. Test
prerequisites are `KernelDeps`, `AuditModules`, `AuditParts`, `JointLoop`,
`JointDrain` and `plan.Extraction{Sites,Replay,Calls}` under `tests.framework`.
Use one module tree for these and the new test objects. In Bash from
the repository root, set `out` to the directory containing that `tests` tree.

```bash
set -eu
export LEAN_NUM_THREADS=1 LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lib=.lake/build/lib/lean
impl=Theseus/Framework/Reconstruction
lake env lean -j1 -R . -o "$lib/$impl.olean" "$impl.lean"
dir=tests/framework/plan
names=(Theseus.Framework.Reconstruction)
for part in Controls Spatial Scan Drain Audit; do
  lake env lean -j1 -R . -o "$out/$dir/Recipe$part.olean" "$dir/Recipe$part.lean"
  names+=("tests.framework.plan.Recipe$part")
done
lake env leanchecker -v "${names[@]}"
lake env lean -j1 --run verification/deterministic/stress/Terms.lean \
  "$out/$dir"/{ExtractionSites,ExtractionCalls,RecipeSpatial,RecipeScan,RecipeDrain}.olean \
  "$out/tests/framework"/{JointLoop,JointDrain}.olean
```

Expect eleven named assumption reports, six module acknowledgements
and seven JSON records. The final command reads the existing objects.
