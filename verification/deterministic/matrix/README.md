# Deterministic verification matrix v1

[The plan](plan.json) reserves cases, comparisons and checks before changing
the proof engine. **Every row is planned.** Neither an experiment nor a Lean
result receives credit from this file. The [matched panel](../panel/README.md)
fixes the known targets and historical charges. The
[launch record](../baseline-policy.json) identifies the predecessor evidence and
its checking environment. Use the same evidence map for both.

## Check the allocation

From the repository root run the following before the first affected
execution and at each checkpoint. No Lean build or transfer source is needed.

```sh
set -eu
d=verification/deterministic/matrix
python3 -I -B -W error "$d/test_check.py"
for phase in 0 2 4 7 11 13
do
  python3 -I -B "$d/check.py" --checkpoint "$phase"
done
out=$(mktemp -d)
python3 -I -B "$d/check.py" --expand >"$out/jobs.json"
python3 -I -B "$d/check.py" --check-expanded "$out/jobs.json"
```

The checker compares the pinned bytes, rejects duplicate JSON keys, checks
the panel's trial order and budgets and derives the full ordered list again
when checking an export. It validates the entire plan before filtering by
due phase. Omitted rows, duplicate positions, changed controls, reassigned
input classes, substitutions between trials and fake success labels fail.
Use the checker from the pinned policy revision. A digest from a submitted
job list alone cannot establish that policy.

| Through phase | Cumulative rows due | Reserved arm slots |
|---|---:|---:|
| 0 | 2 | 6 |
| 2 | 13 | 90 |
| 4 | 22 | 169 |
| 7 | 40 | 423 |
| 11 | 63 | 809 |
| 13 | 75 | 890 |

A slot is one ordered arm of a comparison. It can stand for a whole
validated group, such as the 27 fixed pairs or a replay batch. These counts
are neither command totals nor case success denominators. Keep the ordered
child manifest, failures and controls of every group. Stopped A5 arms retain
their planned positions and the recorded pressure or slowdown reason.
The `identical` pair runs only if A5 lacks equal bases. An unavailable
technique needs a bounded experiment and a minimized limitation.

## How to read a row

* `phase` names the requirement. `start` gives an earlier dependency
  milestone and `due` a later check when relevant. Begin transport as soon
  as the two Phase 2 interfaces are usable. The Phase 1 shared record has
  three applications and the shared mutation due by checkpoint 11.
* `applications` enumerates distinct case selectors, each with a family and
  cohort. A source path anchors a development example. `preserve` names
  existing judgments to retain, in addition to the complete historical
  closure. For new code the selector describes a required behavior. Bind it
  to the exact source, includes, translation, declaration, signature, site,
  type, definition and proof occurrences **after selection and before
  generating adapters**. This preflight cannot check future root contents.
  Unseen identities stay unbound until both engine and selection rules
  freeze. The transfer selectors carry no seed, source or solution.
* `judgment` states what the new check must establish at those occurrences.
  Keep every `Step p .all` choice and live progress. Preserve the exact
  original assumptions, observations, common endpoint where promised,
  remaining ownership, slot charge, generation and lifetime. Keep
  reachability independent from universal proofs. Never use a matching
  source hash in place of a body proof.
* `input` is the intended ceiling for the candidate in its stated role.
  A per-case `inputs` entry takes precedence. Public clients allow contracts
  and matching link facts only. Score each actual proof environment under
  the [class policy](../panel/README.md), including explicit controls and
  assistance. A manual comparator can have a different class. Charge all
  `charge` sites, plus every other handwritten dependency under the union
  policy, including hidden support and erased inputs.
* Each control is `stage:reason` or `stage:reason@case`. Run the comparison
  with the specified control and retain evidence at that stage. The tag
  identifies the proposition, job or policy to challenge. Some challenges
  require a positive proof of exclusion or a recorded safe rejection.
  Compilation failure elsewhere or a timeout earns no rejection credit.
* `replay` lists required root roles. Map these to actual declarations for
  each application and report each role's approved visibility. Audit the
  transitive type and body closure, including private and generated payloads,
  independently of the producer. Check new individual audit roots fresh.
  Preserve inherited case checks and the two isolated aggregate replays
  with their original scopes. Neither an editor snapshot nor historical
  evidence supplies a fresh proof.
* `slot` identifies a planned obligation within this policy. Execution
  records must additionally bind policy and revision, inputs, dependencies,
  role, roots, controls, command, environment, worker settings, seeds or
  ordinals, trial and output identity. Reuse across reports requires all
  of these fields to agree and counts once. A checkpoint run can cover
  already due work at that revision. A plan export cannot validate a run.

## Timing and selection

`compare` runs every named arm once under the serial budget. Keep these
observations descriptive. Every performance or promotion decision requires
separate alternating pairs. Reserve the complete series before starting
measurements, for example with

```sh
python3 -I -B verification/deterministic/matrix/check.py --decision joint --expand
```

Repeat `--decision ROW` for each additional claim and pass the same flags
when checking. Pin that selection in the execution manifest. This retains
all original trials and adds five serial repetitions of the entire selected
comparison, reversing order every other trial. Each arm gets fresh and
repeat outputs with no retained proof answers. The fixed noise, impact,
edit and proper-subproof comparisons always use this protocol. Measure the
simpler control against itself where no matching historical control exists.
Keep fresh replays, first attempts, retries and all censored failures.
Without paired evidence retain the simpler path.

The two incremental edits are fixed in `selections.editA` and
`selections.editB`. Both force a module rebuild while preserving an
independent proof in that module. Within a changed parent, identify the
old node, changed sibling, revalidated current node and the exact skipped
search step. Keep the declaration-only control and live editor separate.
The counter definitions and strict median tests in `limits.incremental`
include validation and retries. Do not infer savings from a wall clock or
a warm Lake hit.

The 16 public mode selections each require generated imported positive
bodies, public callers, paired Lean controls, isolated checks and a fresh
campaign. The source mode additionally requires eligible native membership
tests. Keep internal arms within their assigned rows. Validate coverage
again if the actual public surface changes. Existing campaigns retain
their own counts, budgets and seeds. Finish all fixed groups before
opening a fresh seed. Never use a development fixture for blind credit.

## Positive gates

| Gate | Required rows |
|---|---|
| 1. Actual command overlap | `overlap` |
| 2. Independent composition | `composition`, `map`, `transport`, `substitution` |
| 3. Incremental savings | `edit`, `reuse`, separate `editor` control |
| 4. Five single invocations | `invoke` inside `public` |
| 5. Contract checking | `specification` |
| 6. Whole automatic library | `automatic` before unseen selection |
| 7. Source packages | `packages` |
| Integrated tutorial and downstream edit | `workflow` |

Require the three distinct kernel results `joint`, `transport` and `reuse`
with their original application judgments, controls, audits and replays.
A negative shared-record experiment cannot waive any of them. The final
driver and independent reader must also confirm every earlier gate,
economic impact and transfer threshold. This matrix checks allocation only.
