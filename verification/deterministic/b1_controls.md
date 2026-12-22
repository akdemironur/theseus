# Preserving existing public judgments

The [controller](b1_controls.py) assigns six independent reservations.
[The Lean source generator](b1_control_terms.py) keeps each original
statement, negative test and dependency query in scope. It uses the
actual project headers and declarations. The changed header copies
are isolated within their own output directories. The changed methods
are inspected through their translations only.

| Case | Preserved claim and challenge | Translations | Generated modules | Axiom reports |
|---|---|---:|---:|---:|
| References | Size, slot and access for both linked clients and all selections. Refute a fixed slot index and a fixed reported size. | 5 | 4 | 14 |
| Search | Three dynamically located clients with the original linked results. Reject decrement in place of increment for every site assignment. | 5 | 4 | 12 |
| Next code | Signed intermediate arithmetic, conversion, reference effect and maximum result. Reject the false range. | 4 | 3 | 9 |
| Offset | Signed arithmetic, truth conversion and method effect. Refute the incorrect truth claim. | 4 | 3 | 10 |
| Guarded move | Preserve a skipped operand and prove the evaluated case. Reject a charged skip and an incorrect answer. | 1 | 5 | 10 |
| Guarded pop | Preserve the live resources, return, disposal and absence of a lost pop. Reject an incorrect outcome. | 1 | 5 | 10 |

## How the checks are separated

The selected reference methods retain layout, snapshot, handle and
alias conditions. Exchange additionally requires its own matching
definition and representation. Each adverse translation has its own
shape lemma and contradiction with the checked relation. The index
and capacity lemmas quantify over arbitrary proposed local names.
The search application uses the current declaration lookup and
requires `implementationAt` in each dynamic proof. Original client
claims are checked separately. Conversion witnesses cannot depend
on the corresponding body tactic or completed link. In the guarded
cases the open client sees the public registration before the
implementation. The independent witness cannot import that client
or its provider. The skipped case costs zero and leaves the ledger
unchanged. Execution requires a proof of the right operand.

## Development checks

Twenty translation writes and readbacks covered the six slots, including
the three altered header trees. Both conversion slots use both function
and method translations. The first capacity proof left the coerced
equality unavailable to the arithmetic solver. Applying `Int.toNat` to
the value equality recovers capacity zero, contradicting the unchanged
lower bound of two. With this correction all 24 generated proof modules
compiled and passed named replay, with 65 reports and 33 dependency
checks. Modules common to the development projections came from prepared
inputs. Two unchanged reference modules came from the first attempt.

The six single-job commands include compilation of the application and
test graph at each site. Running them under supervision, obtaining
authenticated resource observations and checking the full independent
inventory remain separate obligations. Each checkpoint after phases 2,
4, 7 and 11 has 36 additional public roots to authenticate. The
`require_companions` routine checks the coverage and order of four
already verified vectors. It cannot certify the underlying measurements.

```sh
v=verification/deterministic
python3 -IB -W error "$v/test_b1_controls.py" -v
python3 -IB -W error "$v/test_b1_resolver.py" -v
python3 -IB -W error "$v/test_b1_resolver_public.py" -v
```

These commands exercise the static policy and synthetic observations.
The [resolver](b1_resolver.md) binds one authenticated job per site.
The supervisor must preserve every earlier attempt and supply the
trusted revision, installed dependencies, limits and execution stamps
to the producer and independent reader.
