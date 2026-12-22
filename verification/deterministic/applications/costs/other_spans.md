# Direct Lean spans for six interactive examples

[The assignment](other_spans.json) covers every Lean file named in
`evidence` for these six [public rows](../applications.json). Each
one-based inclusive interval assigns one primary category to every line,
including comments and blanks. Each physical file occurs once. No file
in this set occurs in the other five rows' direct evidence.

| Task | Files | Historic files | Lines | Spans |
| --- | ---: | ---: | ---: | ---: |
| reverse | 8 | 4 | 667 | 78 |
| growth | 9 | 1 | 510 | 81 |
| tree | 6 | 0 | 314 | 68 |
| failed-body | 6 | 0 | 392 | 83 |
| search | 14 | 8 | 576 | 148 |
| fifo | 14 | 2 | 827 | 175 |
| Total | 57 | 15 | 3,286 | 633 |

## Review conventions

* `setup` includes imports, namespace boundaries, notation and context
  variables. `audit` covers axiom reports, environment and dependency
  checks, endpoint comparisons and independent diagnostic output.
* `specification` covers written contracts and target statements,
  including positive and negative results. `model` covers mathematical
  inputs, event sequences and budgets. `representation` covers concrete
  ownership, descriptions, sites and stores. `domain` covers separate
  mathematical facts about counts, indices and event projections.
* `proof` covers derivations and tactics, including helper lemmas specific
  to an operation. `adapter` includes selection, binding, wrapping a
  supplied rule and connecting interfaces. `hint` covers local instances,
  attributes, resource limits, witness schedules and the tree loop
  annotation. The [measure](../../../../Theseus/Framework/TreeMeasure.lean)
  itself is outside the direct scope. No separate `invariant` definition
  or marked `generated` source occurs here.
* A target line ending in `:= by` counts as statement when the proof
  starts on the next line. An inline proof takes the proof or adapter
  category for the entire mixed line. Internal helpers include their
  signatures in their implementation category. The fixed
  [Search side charges](../../../cost-policy.json) take precedence.
  In `SelectedAt`, lines 36–47 are adapters and 65–70 are proof.
  All of `ImplementationAt` is proof.

## Tags

* `body`, `client`, `link`, `witness` and `control` describe use. Setup
  follows its enclosing role. Linked results can additionally carry
  `adequacy` or `outcome`. The tree's alternate execution is both a
  witness and a control. Deduplicate by path and line before summing.
* `lean` and `direct` identify language and scope. `interactive` records
  the public row's assistance class. `historic` means byte equality at
  the same path in [launch](../../baseline-policy.json) revision `3ad4f14`.
  `development` marks the remaining files. `launch` singles out named
  reference endpoints. `side-charge` marks the frozen Search overrides.
* `physical` marks source bindings, machine state, resource or layout
  work. `math` marks explicit arithmetic, shapes or abstract histories.
  Both can apply. `helper` highlights supporting constructions and
  lemmas. `audit` marks audit code. `collateral` keeps separate examples
  such as scalar protocol checks, failed child construction and unrelated
  ownership audits visible inside the same files.

The table measures direct file coverage. It includes the original
outcome proof for reverse, which is separate from the new structural
link. Failed-body uses a whole translation unit. Its client role follows
the public map's projection of the handler result. A general theorem in
this set receives no shared discount. See the [larger scopes](README.md)
for omitted support, generated inputs, unresolved imports and whole-file
sensitivity. These spans alone establish neither complete authored and
mechanical costs nor an improvement over launch.
