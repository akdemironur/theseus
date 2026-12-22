# Guarded return source counts

Run [guarded_price.py](guarded_price.py) from the project root. With no arguments it reads only sources. The second form also reads the
output directory `out` from the [focused check](../../tests/framework/plan/returned/README.md#reproduction).

~~~sh
price=verification/deterministic/guarded_price.py
python3 -IB "$price"
python3 -IB "$price" "$out/read/open/ReturnOpen.log" \
  "$out/literal/open/ReturnLiteral.log" "$out/read/fixture/Program.lean" \
  "$out/literal/fixture/Program.lean"
~~~

The script uses `scripts/framework_measure.py` to strip comments and count
`WORD` matches, including string contents. It records whole-file hashes.

| Open caller | Statement | Proof body | Timing wrappers | Attributes | Option | Setup | Axiom print | File |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| MixOwnerAll | 21 | 74 | 42 | 20 | 0 | 29 | 4 | 190 |
| ReturnLiteral | 21 | 7 | 0 | 30 | 4 | 14 | 4 | 80 |
| ReturnOpen | 21 | 7 | 0 | 30 | 4 | 14 | 4 | 80 |

Only the first two prove the same open goal for 27. The third returns
42 through a dereference. In both new files lines 5–6 change registrations,
8 sets the heartbeat limit, 9 states the theorem and 10 invokes the rule.
The old body on lines 12–19 costs 116 tokens including seven `owner_cost`
wrappers. Discounting just those wrappers leaves `cpp_share_terms` charged.

Each open route includes 2,477 tokens for `JoinGate`, `MixOwnerMethod` and
`MixOwnerCertificate`. The new route also needs 2,565 for `DischargePlan`
and `Automatic.Inside`, 1,024 for `OwnerInside` and `ReturnRead`, and 85
for the handwritten `GuardedPlan` policy. Even the policy plus one caller
costs 165 against the earlier 148 excluding timing. The named open scope
grows from 2,667 to **6,231** tokens. Both new callers together cost
6,311 when each physical file counts once.

The read link and witness add 273. The read controls and audit add 1,685
plus 379 for `MixOwnerControls`. The literal audit adds 288, the earlier
caller 190 and three `JoinOwner` files 342. `KernelDeps` costs 247 once,
and separate discharge tests cost 808. These bring the named Lean union
to 10,523. Prebuilt imports, tooling and execution costs remain outside.

| Case | C++ client | Generated program | Leaves | Printed recipe | Printed caller including setup |
|---|---:|---:|---:|---:|---:|
| Read | 97 | 6,538 | 4 | 267 | 340 |
| Literal | 92 | 6,597 | 3 | 198 | 271 |

The common header adds 174 C++ tokens once. Only the literal translation
uses `--declarations`. The printed recipe excludes the axiom log line and
replaces the seven-token invocation in a copy. These outputs are separate
from authored input. File counts establish neither speed nor generality
beyond these two clients.
