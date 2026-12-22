# Both clients through eight Queue rows

The original comparison stopped at an empty `pop`. The same eight-row
table now controls the guard, refusal block, skip and success return of
**both** methods. The table does not know the client, initial memory,
argument order, continuation, output address or input values.

[ResidualDispatch](ResidualDispatch.lean) turns a selector's result
and its all-choice execution proof into a segment at the corresponding
source occurrence. `quartet` binds four rows to the definition, statement
path and actual header syntax of one method. Direct interpretation and
term sharing use `interpreterDriver`. The specialized route uses
`residualDriver`, `atSite` and `transition`.

[ResidualCalls](ResidualCalls.lean) proves four complete invocations.

| Situation | Return | Effect |
|---|---:|---|
| Full push | 0 | Queue unchanged |
| Push with room | 1 | Write the tail cell and increment count |
| Empty pop | 0 | Preserve queue and output |
| Nonempty pop | 1 | Write the front value to the outside output, advance the head and decrement count |

Push retires two slots and pop retires one on either exit. Each invocation
assumes the corresponding representation, physical room and ordinary
continuation. The successful cases use the existing signed bounds and
storage premises, including the outside condition for the pop output.
Guard evaluation, writes and unwinding are proved separately from row
selection. The new [resource proof](ResidualQueueLink.lean) follows
[QueueTransitions](../../../Theseus/Applications/QueueTransitions.lean)
for the concrete representation and lifts.

## What the comparison establishes

`interpretedPair`, `sharedPair` and `residualPair` instantiate the same
`clients` proof with the three drivers. All three supply the push and pop
contracts to the original callers. Construction, size and destruction
use the existing implementations. Each `Both` states `VerifiedMain` for
client A at 0 and client B at 20 with no termination exception allowed.
This is an initial weakest precondition. There is no new reachability
witness here.

[The audit](ResidualQueueChecks.lean) checks the application terms and
the three dependency graphs. It excludes the original push and pop proofs,
earlier complete provider and the other two drivers. The specialized
proof avoids `interpret`. The two other proofs avoid the table.
`crossed` swaps refusal and success rows across operations without changing
any literal return value. Every swapped successor has the wrong source
location, for every continuation, stack and store. By comparison, the
two skip successors coincide even though their positions differ. All
reported axioms lie in `propext`, `Classical.choice` and `Quot.sound`.

## Focused reproduction

Continue in Bash with the paths and objects from
[the selector instructions](README.md#focused-reproduction). Include the
public Queue implementations, clients and the audit modules in the build.

```bash
modules=(ResidualDispatch ResidualCalls ResidualQueueLink ResidualQueueChecks)
for name in "${modules[@]}"; do
  lean -j1 -DElab.async=false -R "$dir" -o "$out/$name.olean" "$dir/$name.lean"
done
leanchecker -v "${modules[@]}"
```

| New module | Lines | Lexical tokens | Object bytes | Compile s |
|---|---:|---:|---:|---:|
| ResidualDispatch | 146 | 1798 | 414296 | 1.92 |
| ResidualCalls | 160 | 2441 | 170464 | 0.69 |
| ResidualQueueLink | 140 | 1327 | 254504 | 2.07 |
| ResidualQueueChecks | 96 | 1382 | 345280 | 4.16 |

These are single development observations with prepared imports. Named
replay acknowledged all four in 5.13 seconds. It checks declarations.
The last source file also needs compilation for the audit commands.

An early version ran out of memory after 63.14 seconds. Writing the
out-of-range proof as reflexivity at an explicit empty option avoids
reducing inactive outgoing computations. The three final wrappers visited
549, 549 and 507 terms in table order of the comparison above. All found
six distinct eligible terms and zero reuse. The wrappers share a build.
No speedup follows from these counts, which exclude table construction
and earlier objects.
