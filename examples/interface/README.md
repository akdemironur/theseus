# One UTF-8 boundary, two argument orders

This example demonstrates two things on a 12-line C++ UTF-8 validator
([`decoder.cpp`](decoder.cpp)):

1. **Catching a C++20 evaluation-order bug that passes unit tests:** in
   `first(lead++, lead++)`, evaluating left-to-right rejects invalid UTF-8
   `224 128 128`, while evaluating right-to-left accepts it. Theseus finds and
   proves the 61-step failing path, then verifies the saved-variable fix across
   all 128 C++20 execution paths.
2. **Separating code bugs from weak proof rules:** on the *fixed* C++ function,
   Theseus proves that a restricted set of proof rules cannot derive the
   specification, identifies two conflicting inputs, and synthesizes a
   minimum-cost repair (plus a Lean lift to all 1,024 byte pairs).

To explore the recorded runs in your browser without installing Lean, open
[the interactive demo](../../site/interface/index.html) (works offline).

Run this from the Theseus checkout with the [terminal prerequisites](../../README.md#build-the-sdk).
The [diagnostic driver](../../docs/ProofInterfaces.md) is a checkout tool.
The run prints the location of a new directory and preserves both C++
projects, their locks, reports, proof terms and the final trust audit.

~~~sh
LEAN_NUM_THREADS=2 lake build theseus Theseus.SDK Theseus.Interface.Search
python3 -B examples/interface/run.py
~~~

To keep a specific path, pass `--out /path/to/new-directory`. On an
Apple Silicon Homebrew setup, ensure Clang 22 and GNU coreutils precede
the Apple tools, for example with
`export PATH="/opt/homebrew/opt/llvm/bin:/opt/homebrew/opt/coreutils/libexec/gnubin:$PATH"`.
The run rebuilds and checks evidence several times. Allow a few minutes.

## Reading the experiment

[decoder.cpp](decoder.cpp) takes the lead and second byte of a three-byte
sequence. The last byte is fixed at `80`. The six triples in
[Spec.lean](Spec.lean) are the entire C++ contract. In particular the
function is called with 32-bit `int` arguments on an empty runtime stack
apart from the arguments. The [UTF-8 grammar](https://www.rfc-editor.org/rfc/rfc3629.html#section-4)
forbids the overlong encoding `E0 80 80` and the surrogate `ED A0 80`.

### 1. Incomplete exploration

~~~cpp
return in_range(first(lead++, lead++), second);
~~~

With the arity bound set to 1, the two-argument calls cut exploration.
The report records `unknown`. There is no `Proof.lean` in the bounded
result directory.

### 2. A particular wrong execution

Keep the source and lock. Restore the normal arity bound. On `E0 80 80`
the fixed interpreter evaluates the first argument of `first` first. It
gets `E0` and the check rejects. The unrestricted C++20 model also allows
the other argument to take `E0`. The first argument then gets `E1` and the
check accepts. The driver prints just the decision sites. The full
zero-based successor list is in `argument-order/violation/report.json`.

In `argument-order/violation/Proof.lean`, `App.violation` replays the
path and proves reachability of the wrong outcome. `App.incorrect`
refutes the original claim. The path indices are proof data. Step numbers
can change with a new translation.

### 3. A correct implementation and a deficient proof interface

The runner applies one edit in the second project.

~~~cpp
const int saved = lead++;
return in_range(first(saved, lead++), second);
~~~

The source gets a fresh lock. The specification and rules are identical.
Every permitted execution must return the right integer silently. The
implementation in `saved-lead/hidden/Proof.lean` has both `App.result`
and `App.missing`. The first theorem proves the six machine goals by
direct execution. The second rules out every strategy in the restricted
library at the selected mask.

In [Rules.lean](Rules.lean), a decision commits to one interval **before**
the second byte is visible. That interval rule can then test the second
byte. Two questions encode the three options.

| Site 0 | Site 1 | Accepted interval |
|---|---|---|
| true | unused | `80..BF` |
| false | true | `A0..BF` |
| false | false | `80..9F` |

With the lead hidden there is one shared choice. For example `ED A0 80`
must be rejected, forcing `80..9F`. That interval rejects `E0 BF 80` too,
which violates the other row. The solver returns the conflicting rows and
their residual conditions. Either row alone has a solution.

### 4. Synthesize a minimum-cost repair

| Index | Capability | Cost |
|---|---|---:|
| 0 | Observe whether the lead is `E0` | 1 |
| 1 | Observe whether the lead is `ED` | 1 |
| 2 | Observe the entire lead | 8 |
| 3 | Allow a parametrized rule reading both bytes | 4 |

The prices are explicit experimental choices. The table rule lets the
selector ignore the lead at the cost of moving work into the primitive.
`App.optimal` shows that the two tests together have a derivation and every
cheaper mask fails. There are 16 possible masks. In the final replay,
`App.frontier` proves exactly which ones work. A strategy exists if and
only if the selector can ask both questions, see the whole lead, or use
the table rule. The runner applies the solver's output to the **same**
corrected project and checks the returned table.
Comparing the rows also checks that only the interface changed.

### 5. What generalizes?

[Lift.lean.in](Lift.lean.in) is appended to the accepted proof in the
scratch project before `theseus trust`. The original generated evidence
stays in the `repaired` directory. The proof maps every pair in
`E0..EF × 80..BF` to one of six representatives. Each representative has
the same emitted plans and expected answer. Thus **any** successful
two-flag strategy on the six representatives works at the rule level for
all 1,024 pairs. `App.intervalPolicy` specializes this result to the
strategy returned by the solver.

The execution theorem still covers six triples. The last step generalizes
a decision policy, without claiming a full C++ UTF-8 validator, a SIMD
implementation or a global optimum over arbitrary Lean programs.

## Inspect a run

Set `out` to the printed directory. The commands below run from the
repository root. Replay compares bytes with regenerated evidence. The last
command enables only the table primitive. Its selector needs no visible
lead bits, but it costs more under these weights.

~~~sh
cat "$out/argument-order/violation/Proof.lean"
cat "$out/saved-lead/hidden/Proof.lean"
cat "$out/saved-lead/verification/gate/Proof.lean"
scripts/theseus-interface --project "$out/saved-lead" --target gate \
  --replay "$out/saved-lead/repaired"
scripts/theseus-interface --project "$out/saved-lead" --target gate --mask 3
~~~

## Refresh the interactive page

After a successful run, regenerate the page data from its output directory.
The export includes the proof files and CLI output with short run identifiers.
It omits local paths and full lock files.

~~~sh
python3 -B tests/terminal/interface_example.py --from-run "$out"
python3 -B tests/terminal/interface_example.py
node tests/terminal/interface_demo.js
~~~

The Pages checks compare the example sources and proof text and exercise
the browser logic for all 16 settings and 1,024 pairs. Run `run.py` to
rebuild the proofs and replay them in Lean.
