# Using the cell after a queue's borrowed prefix

A caller lends the queue the first two elements of a four-element array.
It passes a reference to the third as the pop destination. The caller
keeps the allocation ticket and the fourth element. After the queue dies
the caller reads the reference once more, retires the array and returns 9.

[The public consumer](Endpoint.lean) works with any `Queue.Spec`,
positive capacity through 2³⁰, arbitrary legal operation list, ordinary
continuation, operand stack and unchanged trailing slice. It requires
a range covering the entire borrow, output and suffix and the evaluation
and space premises in `Contract`. It constructs the queue, executes all
calls, loads the output after each pop, leaves the scope and reassembles
the slice. Its footprint is exactly `8 + budget ops` new slots.
`RefineQueue.sameBuffer` alone only checks the receiver address policy.

## Storage and observations

[The concrete adapter](EndpointLinked.lean) proves three restrictions.
Every location in the capacity conflicts with an independent output
permission, including unused cells. A surviving output in the same
forward range has the same generation. At the allocation boundary one
past the array is invalid. The output at the end of the **borrow** is
valid in this example because the allocation extends two more cells.

| Operation | Reply | Output after pop |
|---|---|---|
| Push 7, push 8 | Both succeed | |
| Push 10 | Full | |
| Pop | Success | 7 |
| Push 9 | Success at the wrapped position | |
| Size | 2 | |
| Pop, pop | Both succeed | 8 then 9 |
| Pop | Empty | 9 |

[Setup](EndpointCase.lean) prepares the array and reference. A separate
equality fixes the store at scope entry. There are 13 replies and loads
on the stack, 21 new slots, and the fourth cell is still zero when the
borrow ends. Supplying 8 as the old output for the final pop is rejected.
[Cleanup](EndpointExit.lean) uses the recombined permissions to retire
the array. [The public adequacy rule](EndpointResult.lean) excludes all
other final outcomes. [A separate computation](EndpointWitness.lean)
supplies one path for each program with fuel 1,800. The fuel bounds only
the witness. [The final audit](EndpointPaths.lean) checks the two
directions independently, requiring each header link in its respective
public proof and excluding it from the other proof.

The sample uses a constructed instruction stream at an entered scope in
the two linked programs. The result applies to those states. It makes
no claim that either imported `main` contains this stream, and the
existence of a terminating path leaves universal termination open.

## Focused check

Use the [view prerequisites](../../../../verification/deterministic/views.md)
including `RefineQueue` and `tests.framework.KernelDeps`. Set `deps` to
their absolute search path. From the project root with Bash and an unused
external `out`, use the same project toolchain.

~~~bash
set -eu
unset LEAN_PATH LEAN_SRC_PATH
mkdir "$out"
export LEAN_NUM_THREADS=1
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH):$deps"
export PATH="$(lean --print-prefix)/bin:$PATH"
src=tests/framework/views/endpoint
modules=(Endpoint EndpointCase EndpointExit EndpointLinked EndpointAudit
         EndpointResult EndpointWitness EndpointPaths)
for m in "${modules[@]}"; do
  lean -j1 -DElab.async=false -R "$src" -o "$out/$m.olean" "$src/$m.lean"
done
leanchecker -v "${modules[@]}"
~~~

The eight new files cost 703 lines and 8,354 lexical tokens. All eight
modules replayed by name in 10.85 seconds in one focused observation.
The [first audit](EndpointAudit.lean) also checks the overlap, range and
generation arguments independently of the positive script. The costs
exclude existing implementations and the view machinery.
