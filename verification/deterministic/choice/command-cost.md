# Command heartbeat accounting

[CommandCost.lean](../../../tests/framework/choice/CommandCost.lean) is a
development instrument for the incremental comparison. Use it in **every**
compared rebuild with the same module names, options, proof obligations,
instrumentation and budgets. Use one Lean process at a time. The measurement
covers each explicit `cost_theorem` invocation. It cannot establish a
whole-module reduction when other changed commands are unmeasured.

## Small example

Run this from the project root with a fresh external directory. The
instrument imports only Lean. Projects with additional imports can prepend
the directory to the same pinned Lake path for each arm.

```sh
set -eu
d=$(mktemp -d)
export LEAN_NUM_THREADS=1 LEAN_PATH="$d"
src=tests/framework/choice
lean -j1 -DElab.async=false -R "$src" -o "$d/CommandCost.olean" "$src/CommandCost.lean"
cat > "$d/Example.lean" <<'LEAN'
import CommandCost
open Lean Elab

elab "checked_example " rhs:term : term <= expected => do
  CommandCost.search do
    discard <| getConstInfo ``Nat.add_zero
  CommandCost.validation do
    unless ← Meta.isProp expected do throwError "expected a proposition"
  CommandCost.replay do
    Term.elabTermEnsuringType rhs (some expected)

namespace Example
cost_theorem identity : ∀ n : Nat, n + 0 = n := checked_example Nat.add_zero
#print axioms identity
end Example
LEAN
lean -j1 -DElab.async=false -R "$d" -o "$d/Example.olean" "$d/Example.lean"
```

The command accepts a closed monomorphic proposition and a proof term or
`by` block. Write parameters as explicit binders in the statement. It rejects
unresolved variables, placeholders left in the proof, skipped kernel checking,
external tracing and asynchronous elaboration. This is a restricted proof
command. It does not implement theorem modifiers, declaration attributes,
section-variable abstraction or split accounting for non-theorem helpers.

## Boundaries

* The raw interval begins on entry to the command elaborator. It includes
  statement and proof elaboration, unification, validation, replay, error
  handling inside the command, declaration installation, and checking the
  returned theorem type and value. It ends before serializing the diagnostic.
  Parsing, module startup, outer linting, independent kernel replay, CPU and
  process time require separate records.
* The command calls the standard `Lean.addDecl` for the parent. With
  `Elab.async=false`, Lean 4.37.1's `Lean/AddDecl.lean` places a synchronous
  `Kernel` trace around the declaration check. Its scope includes Lean's
  surrounding warning and environment update. This measures the declaration
  check at Lean's boundary. It does not isolate C++ instructions.
* Both expression elaboration and parent installation temporarily enable
  `trace.Kernel` and `trace.profiler.useHeartbeats` with the profiler.
  A high threshold suppresses unrelated retained nodes. The profiler still
  instruments other operations, so use the same instrument version and
  flags for all arms. Do not pool these costs with installation-only
  probes. Lean's `Lean/Util/Trace.lean` reads
  `IO.getNumHeartbeats` at both ends. The reader accepts exact integer
  endpoints below 2^53 and restores the previous trace state. Registration,
  profiling overhead outside that node and the payload comparison remain
  charged to elaboration.
* The checker enumerates newly checked local constants after installation
  and matches their distinct singleton theorem names to the trace labels.
  Each accepted expression-time auxiliary proof has a separate interval.
  Exactly one interval must occur inside the parent installation. All
  declaration intervals must be successful, nonempty and pairwise disjoint.
  A missing check, unexplained extra trace, non-theorem helper, malformed
  label or overlap between checking and search disables the split.
* Use `CommandCost.search` around candidate enumeration and alternatives.
  Place selected-fact reads in `validation`, dependency work in `dependency`,
  proof reconstruction in `replay` and setup in `setup`. Each takes a monadic
  action. A validation that searches can contain a narrower search marker.
  Do not wrap ordinary validation, setup or replay inside a search marker.
  A temporary reference retains markers across failed alternatives and
  restored proof states. It holds no candidate or proof results and is cleared
  on command exit. Interval `ok` means the action returned normally.
  A normal return carrying a negative answer still needs the resolver's
  separate attempt and outcome record.

## Reading records

Each JSON line has schema `theseus.command-cost/2`. `start`, `stop` and
`intervals` use raw heartbeats without dividing by 1,000. Intervals are
half-open. The `kernelLabels` array is in the order of the `checking` entries.
Kernel events are collected after the expression or installation, so
intervals need not appear in chronological order. Recompute their union
separately for each phase. The `expression` interval contains helper checks.
The `install` interval contains the parent check. Subtract only the disjoint
union of outermost search and checking intervals.

```text
raw = stop - start
elaboration = raw - search - checking
```

Validation, discovery, setup and replay totals describe inclusive subintervals.
Do not add them again. Search heartbeats are separate from counted candidate
attempts. Retain unsuccessful attempts and retries.

Use a split only when the command, whole module and independent replay pass,
both `ok` and `split` are true, and every relevant search was instrumented.
Unmatched declarations, invalid time or thread boundaries, a missing
kernel trace, or a failed command leave the
combined raw count with null checking and elaboration fields. An unsupported
configuration may reject the command before producing a record. Ineligible
rows provide no split savings. Exclude hidden work such as transient
declarations rolled back before the environment check, custom asynchronous
tasks and manual counter resets from eligible inputs. This instrument does
not detect every such action in arbitrary metaprograms.

The focused chain fixture installed five helpers, each referring to the
preceding proof, followed by a parent using the last one. Six checked
declarations matched six intervals. It retained both failed nested search
markers. The total was 6,074 raw heartbeats, including 567 for checking,
117 for search and 5,390 for elaboration. Dropping a helper trace and
putting a check inside a search independently forced combined reporting.
A malformed auxiliary application failed in the kernel. These tests
exercise the accounting boundaries. The paired trial, dependency, coverage
and median requirements still apply.

## Diagnostics

With the same tool directory and project root as above, run the chain
and malformed application independently. Expect one split and two
refusals in the first file and a kernel type error in the second.

```bash
export LEAN_PATH="$d" LEAN_NUM_THREADS=1
src=tests/framework/choice
lean -j1 -DElab.async=false -R "$src" "$src/Checked.lean"
cp "$src/KernelFailure.lean.in" "$d/KernelFailure.lean"
if lean -j1 -DElab.async=false -R "$d" "$d/KernelFailure.lean" > "$d/refusal.log" 2>&1; then
  exit 1
fi
grep -F '(kernel) application type mismatch' "$d/refusal.log"
```
