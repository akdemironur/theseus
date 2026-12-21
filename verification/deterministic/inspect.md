# Inspecting and replaying an open obligation

Import [Theseus.Framework.Inspect](../../Theseus/Framework/Inspect.lean).
A bare `cpp_inspect` prints the current unsolved goals as one JSON
object. Use a block to try tactics on selected goals, then continue the
proof with ordinary Lean or the existing VC commands. These are native
Lean tactics. The JSON is a report and has no authority to close goals.

The [award test](../../tests/framework/Inspect.lean) starts with an open
reference contract, an actual import and a link proof.

```lean
  cpp_inspect
    | cpp_probe_at [] => assumption
    | cpp_replay_at [] => cpp_enter using link
  cpp_resume
```

The attempted assumption fails. The second action builds
`Definition.refSpec` from the link, leaving one body obligation. Its
record includes the selected function key `_Z5awardRi`, the linked
program and the term supplying the definition. Its first statement
has source points from `examples/library/award.hpp:4:3` through
`examples/library/award.hpp:4:19`. The last point identifies the
last recorded position, with no inference about the length of the token.
`cpp_resume` finishes the original proof.

## Choosing a goal

One block captures a single frontier of the current named proof.
It retains Lean metavariables for that frontier throughout the block.
The [occurrence](../../Theseus/Framework/Occurrence.lean) root is the
enclosing Lean declaration. One initial goal takes path `[]`. Multiple
initial goals take `[0]`, `[1]`, and so on, in the original order.
Each committed action appends the zero-based index of each returned
premise. Every returned premise is required. Closing one leaves the
other paths unchanged. A missing or ambiguous path is an error.

For example, the branch test imports `Theseus.Framework.VCMode` and uses

```lean
  cpp_inspect
    | cpp_replay_at [] => cpp_vc_if path
    | cpp_probe_at [1] => exact no
    | cpp_replay_at [2] => exact no
    | cpp_replay_at [0] => exact guard
  cpp_replay "branch.positive" => exact yes
```

The branch generates a guard, a positive implication and a negative
implication. The proof for the negative implication fails on the positive
one. The two successful replays remove just their own goals. The old
label-based command still finds the positive branch after the block.
The label is presentation data in the new interface. Equal labels are
allowed, including on distinct occurrences of the same proposition.

A fresh block starts a new frontier. For a trace from the declaration
root, open one block there and perform all measured steps in it.
Paths from different blocks, source revisions or runs need their
respective proof and environment bindings before comparison. The tactic
does not retrieve proofs from earlier edits.

## Reading schema 2

* `trials` preserves attempt order. Each `before` records the selected
  occurrence, parent edge, local declarations in telescope order,
  visible let values, ordinary target and expanded target with
  `pp.all`. The local declaration kind distinguishes auxiliary entries
  from hypotheses. A trial retains its original input even when the
  action succeeds.
* `details` projects the actual type. For instance `Automatic.Right`
  records the stop value, observed choice, input and output models,
  result, starting slot and charge. Cleanup exposes the pending exit
  and queue. `Take` exposes the available assertion, requested assertion
  and proposed frame. Unrecognized judgments retain their whole target
  under the role `premise`.
* `declaration` is inherited from the latest supported proof application
  with a typed `Definition` argument. The current adapters cover
  `Definition.refSpec`, `Definition.write` and `Buffer.implement`.
  A requested name in a contract is separate from that evidence.
  Site hints, legacy resource previews and rule labels come from the
  existing VC metadata. The expanded type remains available when a
  preview is shortened.
* `alternative` identifies a probe. A successful probe also restores the
  saved state. A replay commits only on success. A failed replay ends
  the block and leaves its original goal available. Earlier successful
  replays stay committed. `firstFailure` is the zero-based index of
  the first failed attempt, including probes, or null.
* A successful action records the head constant when present, constants
  in its proof expression and all required child occurrences. A local
  proof term can have a null head. The constant list is a direct
  syntactic inventory. The transitive dependency and kernel audits are
  separate gates. `remaining` describes the live frontier.

Each attempt uses Lean's tactic state snapshot and disables error
recovery. The guard rejects assignment to any other previously open
expression or universe metavariable, changes to other open goals and
their local contexts, admitted terms, duplicate children, reused old
goals and a mismatch between pending proof holes and reported children.
This intentionally rejects tactics which need to instantiate a shared
unknown. Apply those explicitly outside the block. Backtracking covers
Lean's saved proof state. It cannot undo IO performed inside a tactic.

## Development checks and open work

From a checkout with the imports built, run sequentially

```sh
LEAN_NUM_THREADS=1 lake env lean -j1 -o .lake/build/lib/lean/Theseus/Framework/Inspect.olean Theseus/Framework/Inspect.lean
LEAN_NUM_THREADS=1 lake env lean -j1 tests/framework/Inspect.lean
python3 -I -B -W error tests/framework_inspect.py
```

The focused test elaborated nine declarations. It checks linked award,
probe rollback, the three branch premises, a dropped premise, mutation
of an equally labelled sibling, both `Right` cases, a stale path and
an unsupported store tactic. The printed axiom inventories were empty
or contained only `propext`, `Classical.choice` and `Quot.sound`.
The skipped side costs zero and the executed side requires its actual
expression proof. Those generic tests do not exercise the full guarded
owner programs. The optional ledger is recognized by its fully qualified
head and arity. Import the ledger only when a proof needs it. The
[generated write](spatial.md) runs `cpp_replay_at` on an indexed statement
and checks that the open proof imports no implementation or witness.

This is a development draft for the matrix row `diagnose`. Remaining work
includes the concrete erase and both guarded client runs, an exhausted
search control, checks for ambiguous selection, source occurrence
certificates for all adapters, binding generated defaults and supplied
laws, and structured distinctions between missing permissions and missing
rules. The block observes its explicit trials. An internal search hidden
inside one tactic has to supply its own trace. Blinded diagnostics,
independent replay and full checkpoint coverage remain open.
