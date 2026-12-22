# When the selected call refutes the contract

An [unproved exit condition](inspect.md) can have a countermodel on a
state the loop never visits. For a stronger test, ask Lean to execute a
single call in the Theseus machine. In [stride](development.cpp), the
cursor starts at zero and advances by three. At length one it returns
three. A contract requiring the length itself rules out this return.

```lean
import Theseus.Framework.DiscoverInspect
import Theseus.Framework.DiscoverConcrete
import Development
open Theseus Framework Framework.Buffer Mutable

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

cpp_inspect_discovery Exact from Examples.program "_Z6stridePii"
  requires (fun xs _ => xs.length ≤ 2147483645)
  modifies allCells
  ensures (fun xs _ a v => a = xs ∧ v = .num xs.length)
  on "exit" from 0 take 2

cpp_refute_call overshoot from Exact.selected input [0] key 0 within 96
#check overshoot
#print axioms overshoot
```

The last command before the checks supplies the input, extra scalar and
machine step budget. Discovery uses zero for the unused scalar in the
two-parameter case by convention. The command computes the answer and
proves `Concrete.Disproves Exact.selected Exact.allowed Exact.writes
Exact.result [0] 0 3`. The proof covers all of the following facts.

* The plan came from the selected function. The input satisfies the
  precondition and fits signed integers.
* Starting with a call expression, the machine has an execution in
  `.all` mode reaching the specified normal return.
* No list of the input length can satisfy the proposed postcondition
  with that result. The operational contract for this selection,
  argument layout, frame and slot count is false.

## Why a single call suffices

[The general theorem](../../../Theseus/Framework/CallRefutation.lean)
starts from the empty ghost heap, checks a batch containing one permission
per live integer and obtains the slice needed by `Mutable.Contract`. It
uses the contract at an empty continuation. The ordinary weakest
precondition rule and `wp_walk` imply that a normal return on **any** such
path admits output data of the right length satisfying the postcondition.

[The command](../../../Theseus/Framework/DiscoverConcrete.lean) builds
a caller memory with a named array, creates arguments in the selected
parameter order and checks each argument evaluation. An empty list
borrows zero elements from a one-element allocation. The memory is a
permitted call state. There is no claim that a particular `main` reaches
it. The C++ body comes from the import unchanged. Kernel reduction
proposes the normal value, and the proof checks the machine computation,
the resource premises and the contradictory postcondition separately.
The diagnostic does not assume an induction result or an abstract row.

| Function | Array | Extra argument | Wrong expected result | Actual return |
|---|---|---:|---:|---:|
| stride | [0] | unused | 1 | 3 |
| weigh | [−2, 0] | unused | 4 | 3 |
| classify | [] | 3 | 1 | 0 |
| classify | [5, 0] | −2 | 3 | 2 |

[The checks](ConcreteChecks.lean) fix these four answers independently.
[The audit](ConcreteAudit.lean) uses the existing all-input proof to
inhabit the same contract predicate with the relaxed result. It checks
that the valid target, an empty input where exact length happens to hold,
an excluded input, an out-of-range integer, insufficient steps and a
budget above 1,024 yield no theorem. An inconclusive result can also arise
from a fault, a noninteger return or an arithmetic implication beyond
simplification and linear reasoning. The checker does not search arrays
or disprove properties that require observing the final array contents.

## Reproduction and cost

Use the [inspection setup](explain.md#focused-check) with the installed
development translation, `InspectChecks`, `Exploration`, checked batch rules
and audit modules. Keep the four output paths private and put the output
tree first on `LEAN_PATH`.

```bash
set -eu
for m in CallRefutation DiscoverConcrete; do
  lean -j1 -DElab.async=false -R . -o "$out/Theseus/Framework/$m.olean" "Theseus/Framework/$m.lean"
done
for m in ConcreteChecks ConcreteAudit; do
  lean -j1 -DElab.async=false -R tests/framework/discovery -o "$out/$m.olean" "tests/framework/discovery/$m.lean"
done
leanchecker -v Theseus.Framework.CallRefutation Theseus.Framework.DiscoverConcrete ConcreteChecks ConcreteAudit
```

The two optional modules add 74 and 133 active lines, 963 and 1,930
source tokens. The examples and audit add 29 and 51 active lines, 319
and 598 tokens. This excludes the earlier inspection commands, imported
program, generated proof terms, object bytes and dependencies. These are
development costs for additional diagnostics.
