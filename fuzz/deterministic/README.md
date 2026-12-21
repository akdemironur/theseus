# Opt-in generated proofs

For read-only integer queries, see the [generated body and caller property](readonly.md).

## One generated branch proof with residual selection

This opt-in property uses the locked [proofs example](../examples/proofs.rs)
and the [scalar source and proof generator](../proof_scalar.py). It leaves
the existing campaigns, Rust targets and acceptance suites unchanged.

Use the pinned, built project and the existing `proofs` binary from
`cargo build --locked --manifest-path fuzz/Cargo.toml --example proofs`.
Set `support` to a trusted Lean object root containing Theseus and the
[residual selectors](../../tests/framework/residual/README.md). Set
`audit` to the root containing `tests/framework/KernelDeps.olean`,
`AuditModules.olean` and `AuditParts.olean`. Both may use the same root.
Choose a new external output directory. Run from the repository root.

```sh
python3 -I -B fuzz/deterministic/residual_property.py "$out" \
  --support "$support" --audit "$audit" --seed 8731209 --index 0
```

### Domain and oracle

The branch generator draws four comparison and update spellings,
a threshold `n` from 2 through 20 and an increment `k` from 1 through 7.
The open callee accepts every live canonical integer reference with
value `x` between 0 and 100. It writes `y = x < n ? x + k : x - 1`
at that same location and returns twice `y`. Both conditions are
inhabited. An increment starts below 20, and a decrement starts at
2 or higher. All comparisons and signed intermediates fit.

The caller initializes one live local to `n + k % 3 - 1`, calls the
operation by reference and adds its result to the updated local.
The generator's independent mathematical model predicts the sum before
import. Only the final audit sees the numerical prediction. The body
and caller proofs use the symbolic operation contract.

One invocation draws 32 triples, checks all four source structures,
all three threshold positions and at least 16 distinct renderings,
and validates the locked boundary triples. It imports only the chosen
zero-based draw. The generator shrink check starts with the largest
`n + k` draw. It keeps the shape and `k % 3`, strictly reduces the sum
and checks that predicting the old cell value is still wrong. This is
a generator-level synthetic fault. It does not minimize a Lean failure.

### Proof boundary

The driver pins private copies of the CLI and generator, records their
identities and uses the pinned `THESEUS` for a write and read-only check.
The generated program, shared rules, contract, body, caller, link and
audit have separate object directories. The caller and body do not see
one another's proof modules. Their shared input includes the generated
program. [ResidualProof.lean](ResidualProof.lean) takes the checked first
row of the callee to enter its branch and the first row of the caller
to enter its scope. Each table also selects the actual return statement.
The usual scalar rules discharge updates, returns, the reference call
and cleanup. Truncated tables are refuted in Lean. Separate negative
modules must reject a wrong statement form at each selector and leave no
object file.

The audit checks the concrete result type, requires both selected steps
in the linked proof and excludes the ordinary branch and main-entry
shortcuts. It checks all generated module parts, six named axiom reports
and the allowlist. The final kernel replay must acknowledge all seven
positive modules. The driver writes the commands, statuses, source
pins, generator outputs, logs and result in `record.json`, preserving a
failure if a stage stops. This property tests proof construction and
selection. It makes no native execution or differential claim.

The focused development draw at seed 8731209 and index 0 had shape 3,
threshold 20 and increment 3. The caller started at 19 and the linked
proof established 66. During development the generated branch needed
an explicit comparison proposition. The corrected body and following
stages passed using the same already imported program and checked
prerequisites. The complete driver
also checked the threshold case at index 2 of the same seed. It drew
shape 2, threshold 16 and increment 4. The input 16 takes the decrement
branch. The resulting value 15 and returned value 30 give 45. Both
invalid selectors were rejected and seven modules were acknowledged.
Use the command above with `--index 2` to exercise this path.
