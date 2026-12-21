# Rejecting the wrong increment

Use [bad_supply.py](bad_supply.py) with the accepted [commuting edit](../edit-package/workflow.md)
and the separate output from [BadControl](../edit-package/BadControl.lean).
Set `RELINK` to the directory containing `source`, `installed` and `work`, and
`REJECTED` to the directory containing `input.json`, `native` and `logs`.
Run from the original checkout with the same toolchain, importer and absolute paths.

```sh
python3 -IB verification/deterministic/package-audit/bad_supply.py "$RELINK" "$REJECTED"
python3 -IB verification/deterministic/package-audit/test_bad_supply.py "$RELINK" "$REJECTED"
```

The reader reconstructs the source bundles, include order and relevant successful
build records. The header changes only from `value = 1 + value;` to
`value = 2 + value;`. Each of A, AB, ClientAB, BA and ClientBA changes only
the header digest and one literal at line 12, column 13 in the native Lean file's
source metadata. The declaration tables stay byte-identical. Each write, readback
and compile succeeds. The five native replay acknowledgements are complete.

Of 19 recorded commands only `Accumulator` fails. The same provider source
and public contract reach `Eval.lit` at `Accumulator.lean:111:39`, where the
literal 2 conflicts with `Value.num 1`. No provider object survives. The four
dependent `sorryAx` diagnostics are compiler recovery output and carry no credit.

[BadSites](../../../tests/framework/edited/BadSites.lean) independently checks
the positions, incompatible literal and linked prefixes. Both clients return 8,
which refutes the result 7 in each order. The reader requires all eight named
assumption reports and the recorded replay of this isolated control module.

The [39 mutations](test_bad_supply.py) exercise the saved records in memory.
The reader ignores the contents of `bad.json`. It trusts the checkout, tools and
retained evidence, checks their consistency and runs no Lean or importer jobs.
This focused control earns no additional verified body or performance credit.
