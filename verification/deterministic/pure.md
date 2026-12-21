# Local arithmetic certificates and equality proofs

These opt-in Lean development comparisons use the same statements on
both sides. No external solver or native evaluator is needed. The public
default stays unchanged.

| Judgment in `tests/framework/pure` | Direct arm | Replayed evidence | Separate obligations |
|---|---|---|---|
| `Sites` next-code reference call | `Native.referenceSpec` | `Certified.referenceSpec`, two narrowing paths | signed input, representation, effect and write |
| adjusted offset projection | `Native.methodSpec` | `Certified.methodSpec`, two signed bounds and unsigned subtraction | coercions, evaluation order and final fit |
| circular queue sites | `Native.queueSpec` | `Certified.queueSpec`, sum and single-turn bounds | capacity, natural subtraction and actual push/pop Eval |
| `SaturateSites.Pop` | `Directed.pop` | `Replay.pop` | circular index, dependent cast and updated representation |
| `SaturateSites.Reverse` | `Directed.reverse` | `Replay.reverse` | permutation, step and finish of the selected iteration |

The queue and reverse judgments are local. The calls in the first two
rows prove the enclosing reference and projection specifications.
`Sites` and `SaturateSites` give the exact boundaries. Prefixes of a
larger body earn no additional complete call.

## Trusted implications

`Theseus/Framework/Pure.lean` interprets linear rows over three integers
as nonnegative affine forms. Citations index the actual premise vector.
Addition, scaling, slack, a split against the integer complement and a
closed contradiction produce a row. `Linear.replay` needs both validity
of the vector and exact checked output. Modular edges are ordered pairs
of terms. Reflexivity, rewriting by an equality premise, literal
divisibility, width-specific reduction, addition, subtraction and
composition imply congruence at 32 or 64 bits by `Modular.replay`.
Source interpretation still requires the explicit conversion lemmas.
Both checks cap context and proof cost at 64. Modular endpoints and
payload each have a 128-node bound. `PureHints` uses internal bounded
search. `Proposals` checks seven exact successes and three unknowns.
Unknown leaves the original proposition open.

`Saturate.lean` checks the law, direction, context and connected path
inside one interpretation. `SaturateGraph` proposes a path and checks
all retained paths to representatives. `SaturateProposals` fixes the
two concrete fixed points.

| Island | Nodes | Classes | Merges | Extracted proof nodes | Directed primitive rewrites |
|---|---:|---:|---:|---:|---:|
| offset | 15 | 9 | 6 | 8 | 3 |
| sequence | 13 | 8 | 5 | 7 | 2 |

Proof nodes include congruence and transitivity. The columns count
different units. They establish neither a timing improvement nor a
reason to promote the experiment.

## Reproduction and controls

Use the project Lean environment with existing imports available.
Compile each stem with `lake env lean -j1 -R . -o "$out/$stem.olean" "$stem.lean"`
using a module-relative output tree on `LEAN_PATH`. Make parent directories
first. Keep the generated object paths ahead of any older copies.

1. Build `Theseus/Framework/{Pure,Saturate}`. In `tests/framework/pure`
   build `Sites Native Replay Certified Controls SaturateSites
   SaturateDirected SaturateReplay SaturateControls` in that order.
2. Build `Theseus/Framework/{PureHints,SaturateGraph}`, then
   `Proposals SaturateProposals`. Neither independent proof arm imports
   these producers.
3. Build `tests/framework/{KernelDeps,AuditModules}`, then the local
   `Audit SaturateAudit Closures`. Pass the resulting dotted module
   names to `lake env leanchecker -v`. The audits inspect dependencies
   and required source bridges. The module traversal includes private
   helpers, instance arguments and named controls. It rejects missing,
   duplicate and empty inventories. The assumption allowlist is
   `propext`, `Classical.choice` and `Quot.sound`.

`Controls` and `SaturateControls` include countermodels, bad indices,
missing or irrelevant evidence, width changes, signed overflow, zero
capacity, stale cells, changed island and a path that revisits a vertex.
The audits exercise forbidden forwarding and instance dependencies.
Graph fuel exhaustion and unsupported hints return no proof. These
checks leave the full panel dispatch and cost comparison open.
