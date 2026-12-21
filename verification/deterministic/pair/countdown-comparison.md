# Three proofs for the same countdown methods

All three routes prove the following statement in
`Accumulator.Comparison` for the [countdown C](equal.md).

```lean
∀ {p : Program}, Header.Linked Pair.equalA p →
  Spec p Equal.advance.key Equal.get.key Equal.view
```

The [unchanged clients](../../../tests/framework/clients/AccumulatorClient.lean)
use the bounded value exposed by A. C stores remaining capacity.
The comparison starts with C's selected invocation, physical read,
decrement and indexed update proofs. The [links](../../../tests/framework/pair/CompareCountdownLink.lean)
share the existing C constructor proof, the two selected entries, four
constructor slots and one-field retirement. The only varying argument
to each client is the method proof.

| Source | Derivation | New whole-file tokens for that route |
|---|---|---:|
| [Direct](../../../tests/framework/pair/CompareCountdownDirect.lean) | Split at public value 10. Prove each branch's write set, return, indexed update and observer directly. | 864 |
| [Manual](../../../tests/framework/pair/CompareCountdownManual.lean) | Supply the relation and a record of seven laws, including a proof for every allowed reply. | 1,789 |
| [Match](../../../tests/framework/pair/CompareCountdownMatch.lean) | Search 22 affine encodings. Check the selected relation against the original view by definitional equality. | 2,421 |

## How matching works

[The private rule](../../../tests/framework/pair/CompareCountdownPrivate.lean)
proves a method pair over an integer field. It specifies when a call
is allowed, how much room it needs, its slot charge, next field value,
permitted replies, possible writes and observer. [The conversion](../../../tests/framework/pair/CompareCountdownRule.lean)
keeps the same site and address, support, frame, empty event word and
permissions under a new interpretation of the integer. It uses the exact
charge equality in both the input room check and the output effect.

[The search](../../../tests/framework/pair/CompareCountdownSearch.lean)
tries `b + n` then `b - n` for each b from 0 through 10. Its proof
converts the finite row check into laws on every integer satisfying
`Bound`. It rejects identity and returns `10 - n`. At n = 10 the reply
must be zero and no write may be permitted. The supplied model, physical
effects and lifetime proofs remain manual. The search generates the
representation choice and the proof of the simulation laws for the
fixed bounded public contract.

## Results and controls

Each column of [the results](../../../tests/framework/pair/CompareCountdownResults.lean)
includes the reclaimed live return cut, `VerifiedMain`, safety of every
finite prefix, the empty destructor word on every completed walk and
the outcome equivalence. Existence uses the existing independent C
execution witnesses.

| Main | Direct | Manual | Matched | Only outcome | Final slots |
|---|---|---|---|---|---:|
| step | stepD | stepM | stepG | normal 4 | 7 |
| refuse | refuseD | refuseM | refuseG | normal 10 | 8 |

[The controls](../../../tests/framework/pair/CompareCountdownControls.lean)
prove that two alternative private contracts hold for the actual refusal
executable. One requires positive capacity. The other permits an extra
success reply. Both pass at public value 9 with the intended encoding
and fail at 10. No encoding can make either meet all seven laws.
Search also rejects a write permission at refusal and a two-slot
method. The actual two-field alternative spends a fifth constructor
slot. Reusing A's header fails on both C executables despite the same
advance key and signature. The selected update changed from assignment
to decrement.

[The audit](../../../tests/framework/pair/CompareCountdownAudit.lean)
compares declaration types, requires each physical proof and forbids the
previous C simulation, public method and completed client proofs in the
new routes. It checks the individual raw proof occurrences of
`Accumulator.Equal.remaining.eq_1` in Manual and Direct, whose signatures
agree. The open clients have no provider or comparison dependency.
This comparison concerns the two selected callers. It establishes no
equivalence for arbitrary contexts.

## Focused reproduction

From the repository root use Bash and the existing objects described in
[equal.md](equal.md). Set `a` to the accumulator directory with `public`,
`native` and `providers`, `c` to C's `objects` directory and `support` to
the root containing `tests/framework/{KernelDeps,AuditModules,AuditParts}.olean`.
Put `support` before `providers` so the entire tests namespace is visible.
Use a new absolute directory `out` for the ten flat modules.

```bash
set -eu
mkdir "$out" "$out/objects"
export LEAN_NUM_THREADS=1
export LEAN_PATH="$out/objects:$(lake env printenv LEAN_PATH):$c:$a/public:$a/native:$support:$a/providers"
src=tests/framework/pair
mods=(CompareCountdown{Rule,Private,Search,Direct,Manual,Match,Link,Results,Controls,Audit})
for m in "${mods[@]}"; do
  lean -j1 -R "$src" -o "$out/objects/$m.olean" "$src/$m.lean"
done
leanchecker -v "${mods[@]}"
```

The focused check returned 31 named assumption reports within the
project allowlist, one duplicate equation notice from the audit and
ten replay acknowledgements. The check reused compiled translations
and client objects. The reported tokens use `scripts/framework_measure.py`
on whole files. Manual and Match each include Rule and Private once
(1,570 tokens). Match includes Search (742). Link and Results together
add 594 shared tokens and Controls and Audit add 2,165. The ten new files
total 6,263 tokens with overlap counted once. The ten existing files
AccumulatorPublic, Accumulator, AccumulatorClient, AccumulatorBindings,
AccumulatorLifetime, EqualBindings, EqualProvider, EqualLifetime, EqualLink
and EqualWitness contribute 16,732 further tokens. That sample includes
unused declarations and excludes the other dependencies, alternative
control modules, C++ and generated input. For this single provider the
direct method uses the least new source. The [earlier inventory](substitution-cost/README.md)
prices whole implementations separately. These counts imply no timing
or amortization claim.
