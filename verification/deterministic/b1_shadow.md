# A5 proof occurrence comparison

The [controller](b1_shadow.py) uses a pair of role modules from the
same independently validated [overlap experiment](b1_overlap.md).
It fixes the case `scalar.000-reference` and reads its serial inputs
at the original location. The [probe](occurrences/Shadow.lean) and
[occurrence rules](occurrences/README.md) retain their own evidence
requirements. A command acknowledgment alone gives no credit for a
proof body.

| Ordered owner | Required observation |
|---|---|
| Isolated | Load an independent environment for each role and record its exact import parts and term dependencies. |
| Immutable base | Share only the validated initial environment and compare the two independent children with the isolated observations. |
| Shared graph | Reuse only the approved external graph. Check the controls independently of the two measurements. |
| Conditional | Read the three results, their assumptions and controls. Exhibit a real pair with identical imports, which makes the three fallback executions unnecessary. |

The serial record contains 23 cases and 137 arguments. The comparison
copies Program, Body, Facts and Caller to one private directory. The
two eligible roles have four and seven roots respectively, including
two physical copies of `Fits.eq_1`. Caller supplies the contrasting
import list. The reader checks origins and roles, ordered imports,
sibling exclusion, duplicate dispositions, closure and assumptions by
declaration. It checks each predecessor stamp against the same review
and requires every event to fit its owning interval. Internal clocks
are components of elapsed process time. Extra time within an owner
and the supervisor's separate overhead must be accounted for once.

The last owner covers three conditional keys together. It has to
validate the actual pair. A missing result or mismatch stops the
comparison. Neither proves the absence of a suitable pair. This path
has no alternative workload and cannot silently book a fallback.

## Reading the results

Use `approved` to reconstruct the four jobs, then `produce` in order
with the protected A5 stamps, earlier result stamps and the same
worker ceiling. Only an authorized supervisor may supply the child
callback, enforce the limits and seal observations. Call `check` with
the four authenticated stamps. The reader reopens the pilot under
its lock and compares all raw outputs. The result assigns no adoption
or body credit.

```sh
v=verification/deterministic
python3 -IB -W error "$v/test_b1_shadow.py" -v
python3 -IB -W error "$v/test_b1_resolver.py" -v
python3 -IB -W error "$v/test_b1_resolver_public.py" -v
```

Ten synthetic tests exercised the reader including a changed proof
graph, reordered inputs, tampered evidence with renewed hashes,
failed commands and missing prerequisites. The public fixture checks
four ordering edges starting from the A5 verdict. It supplies no new
measurements or eligibility observation.
