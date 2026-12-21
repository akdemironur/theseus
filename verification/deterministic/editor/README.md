# Live Lean snapshots for the two fixed edits

This opt-in observation uses the project's Lean 4.37.1 distribution on a separate
workspace. It has no connection to a running editor. It never feeds fresh acceptance,
kernel replay, proof receipts, reuse counters or a speedup threshold.

## Inputs and scope

Use the public development outputs described in [maintenance](../maintenance/README.md)
and [the edit pair](../pair/edits.md). Set `E` to their external evidence root and
`OUT` to a new directory under an existing external directory without a Lake project.

```sh
python3 -I -B verification/deterministic/editor/snapshots.py \
  "$E/maintenance-01/fresh-02" "$E/reuse-01/check-03" \
  "$E/master-01/pair-01" "$E/edits-gen-01/final" "$OUT"
python3 -I -B verification/deterministic/editor/check.py \
  "$E/maintenance-01/fresh-02" "$OUT"
```

Use trusted local inputs. The collector requests no build and loads a fixed list of
prerequisite objects, excluding both receipt parents. It compares the native source
closures, the prescribed replacements, the fresh translations, receipt data and proof
sources against the maintenance release. It also checks the selected installation
and project search roots. The compiled dependencies, local toolchain and collector
are trusted for this observation. The data checker cannot authenticate a server run.

In A then B order the worker observes two documents per edit.

* The generated document changes between the exact original and edited importer
  outputs. The C++ changes are the hit increment rewrite and the saved pointer in
  `OwnerCell.reset`. This check does not invoke the importer.
* The parent document contains the corresponding `ReceiptCount` or `ReceiptReset`
  module, including the receipt, local proof, occurrence and observer. Version 2
  is the verbatim current file. There is no separately authored old receipt file.
  Version 1 specializes that same wrapper to the original program and getter,
  using the original branch from `ReuseCount` or `ReuseReset`. The declaration
  names, boundaries, imports and receipt remain fixed. Both versions are saved.

Both generated translations already exist as prerequisites of `Compare`. The
parent edit changes which one is selected. The generated-buffer observation and
the parent observation are separate. This does not measure a dependent rebuild
or simulate unsaved changes across modules.

## Protocol and evidence

One stdio server runs with `-j1` and `LEAN_NUM_THREADS=1`. The collector closes
each document before opening the next. A single `didChange` sends disjoint
line ranges in descending order to the same URI. Each version has its own
`textDocument/waitForDiagnostics` barrier, diagnostics, file progress, hover
and interactive-goal probe. An RPC on the original worker session must succeed
after the change. No reconnect fallback is allowed. The proof probe also requests
`$/lean/plainGoal` at the changing sibling. See the pinned distribution's
`src/lean/Lean/Data/Lsp/Extra.lean` and `Lean/Server/Test/Runner.lean` for the
Lean-specific protocol. A 240-second deadline, 4096 received frames and a
4 MiB per-frame limit bound the session.

`session.json` records startup, preparation and live time separately. Each
version record contains the wait interval from sending the buffer through its
diagnostics barrier, then the time for the queries. These intervals include
transport. The open interval includes worker setup and dependency loading.
The record retains ordered progress packets, complete diagnostic publications,
the queried positions and results, and the applied ranges. It retains no
interactive object handles. File progress is observational. It cannot establish
which search steps ran, what work Lean reused, or savings at a proof node.

The offline checker reconstructs the edited bytes and checks versioned reports,
the parent type and program, both axiom messages at their exact new positions,
and the changed B assignment goal and allocation charge. Its in-memory controls
reject prior-version diagnostics, missing publications, prior source ranges
relabeled as current, stale progress, wrong hovers or barriers, error packets,
missing declarations, worker reconnections and incomplete edits on each pair.
It rejects a report claiming fresh acceptance. No control opens a new session.
