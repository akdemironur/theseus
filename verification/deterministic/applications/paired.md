# Paired diagnosis on eleven public tasks

At each [public application](README.md) we selected one real verification
condition. The two broken versions each left one open goal. All eleven
repairs produced theorems. The same test at a moved expression also
passed, outside the eleven. The inputs and traces are available in
[the expected records](diagnostics.json) and the Lean sources below.

## What the classifier sees

[Probe](../../../tests/framework/diagnostics/Probe.lean) gets a proposition
and an expression or source projection. It introduces binders, tries
visible checked theorems marked `cpp_vc_rule` and tries local assumptions
on their premises. Ties between equally short residual lists use registration
order. It accepts the first complete result and restores the saved
metavariable state between trials. It receives no treatment label,
answer, filename or task table. The location is read from the supplied
node and used for reporting only. The order of the two mutations varies.

* With a premise omitted, the matching rule still applies and leaves the
  particular bound, resource or other side condition below.
* With its registration absent, the same goal and all its original
  hypotheses remain. The result is `no-applicable-rule` for this
  bounded search. A non-proposition or unresolved data argument can
  instead give `incomplete-search`. Ill-typed and unsupported projections
  fail elaboration. None of these outcomes refutes the program.
* Each repair restores one premise or one local registration. Restoring
  neither change for its corresponding broken probe leaves the goal open.
  This is minimal in number of edits among those two prescribed actions.
  The panel does not optimize an arbitrary replacement proof.
  `#cpp_probe_vc` only reports obligations. `by cpp_apply_vc` constructs
  the separate named proof with the same resolver.

[Site](../../../tests/framework/diagnostics/Site.lean) checks the selected
definition, modeled signature, function index and child path using
`Occurrence.At`. [DiagnosticAudit](../../../tests/framework/diagnostics/DiagnosticAudit.lean)
checks each occurrence, the head of the actual repair proof and the exact
binder consumed by a rule argument. It checks dependencies and reports
the context, expanded judgment and argument index. Four operation sites
and the moved copy register typed adapters. The other sites use existing
lemmas directly. The local projections and adapter statements are authored.
This scripted test blinds the classifier to the mutation. Humans selected
the cuts and reviewed the expected messages. The experiment measures
neither human usability nor autonomous fault localization from raw C++.

## Results

Each row has one residual for each mutation, zero extraneous goals and
zero residuals after repair. Tokens measure the restored premise with
its arrow using the project lexer. Registration is one change even for a
qualified theorem name. The sources include the full statements and
repairs, including angle brackets, defaults and namespaces where needed.

| Cut | First reported site | Omitted premise | Tokens |
|---|---|---|---:|
| [Award](../../../tests/framework/diagnostics/AwardSite.lean) | award.hpp 5:10 | Doubled score fits | 11 |
| [Erase](../../../tests/framework/diagnostics/EraseSite.lean) | erase.cpp 2:12 | Range bound and validity | 7 |
| [Reverse](../../../tests/framework/diagnostics/ReverseSite.lean) | int_list.hpp 32:7 | Detached node designates its successor | 8 |
| [Queue](../../../tests/framework/diagnostics/QueueSite.lean) | queue.hpp 15:5 | Push input fits | 3 |
| [Growth](../../../tests/framework/diagnostics/GrowthSite.lean) | mini_vector.hpp 70:7 | Live index slot at current prefix length | 28 |
| [Unique](../../../tests/framework/diagnostics/UniqueSite.lean) | unique_int.hpp 18:5 | `P ⊢ representation.own γ s h` | 11 |
| [Tree](../../../tests/framework/diagnostics/TreeSite.lean) | tree.hpp 17:22 | Right child at the next table entry | 11 |
| [Constructor](../../../tests/framework/diagnostics/FailedBody.lean) | body_failure.cpp 16:65 | Throw does not escape a cleanup barrier | 17 |
| [Search](../../../tests/framework/diagnostics/Search.lean) | search.hpp 39:39 | Position before end | 6 |
| [FIFO](../../../tests/framework/diagnostics/Fifo.lean) | parallel.cpp 18:10 | Output argument denotes the requested cell | 24 |
| [Combined](../../../tests/framework/diagnostics/CombinedSite.lean) | combined.cpp 9:10 | Destination supports an empty owner | 10 |
| [Moved award](../../../tests/framework/diagnostics/MovedSite.lean) | moved.hpp 7:10 | Same bound and same function signature | 11 |

Unique uses the current release invocation and `Rule.consequence`. With
the ownership entailment absent it leaves exactly that entailment. Removing
the registration leaves the invocation, even with the entailment available.
Search uses the signed four-element pointer specialization. FIFO additionally
checks that worker `second` calls `take`. The tree discharges the removed
lookup after pushing the left child. The moved copy uses the native importer,
a newly selected definition and the same reference verifier.

## Run and inspect

Use a pinned Lake build including the [invocation modules](../../../tests/framework/invoke/README.md),
`Framework.Occurrence`, `SelectionMode`, `TreeStack` and the
project modules imported in the twelve fixtures. Use absolute paths.
Set `inv` to a root with the compiled `tests/framework/invoke` modules
Award, Erase, CircularView, Queue, PointerView and Unique. They can come
from the ordinary worker outputs under their original module names.
Set `support` to the colon-separated roots for `EraseInput`,
[TreeLibrary](../../../tests/framework/tree/README.md), and
[CombinedBindings with its public and native inputs](../pair/combined.md).
Choose a new external directory `out`. From the project root run

```bash
panel=tests/framework/diagnostics/panel.sh
bash "$panel" --plan "$inv" "$support" "$out"
bash "$panel" "$inv" "$support" "$out"
bash "$panel" --check "$out"
```

The launch command imports and checks the moved header, compiles the
probe and repairs, writes `logs/*.log` and `parents.log`, checks the
16 focused module acknowledgements in `focus.log` and runs the readers.
The last command reads only those existing outputs.
[Report verification](diagnostics.py) checks the source pins and every
displayed goal in order. [Its controls](test_diagnostics.py) reject
33 mutations. [Parent verification](diagnostic_parents.py) requires
the reviewed parent log digest and exactly one dropped premise between
the corresponding probe statements. Its controls reject 24 mutations
of those statements. Formatting changes require review.

The development commands compiled the modules individually, using one
Lean thread. The parent observations took 5.71 seconds and focused module
checking took 22.27 seconds. The 20 named assumption reports include
16 panel reports, three for the moved case and one for site binding.
The public wrapper packages those commands. The matched preparation
paths, installed imports, generation of earlier translations and execution
records are trusted inputs to this focused check. A report on its own
does not prove that any command ran.
