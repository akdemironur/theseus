# Diagnosing a proof interface

When a proof fails, there are two completely different reasons: either the C++
function itself violates the specification, or the C++ is right and the proof
rules available across a module/abstraction boundary do not expose enough
information. For an interactive browser walkthrough on a UTF-8 validator, see
[examples/interface/README.md](../examples/interface/README.md) or open
[site/interface/index.html](../site/interface/index.html).

The checkout command [theseus-interface](../scripts/theseus-interface) takes
a locked semantic claim and a separate library of proof rules. It checks
the C++ behavior once, searches for choices that work across **all** inputs,
and checks a least-cost alternative. The C++ source, argument orders and
assertion stay fixed when the choice of tools changes.

| Result | What has been established | Evidence |
|---|---|---|
| `verified` | The program meets the claim and the current library has a common strategy. | `App.result`, `App.currentStrategy`, `App.currentProof` |
| `incorrect` | A finite sequence of permitted machine steps reaches an incompatible outcome. | `App.violation`, `App.incorrect` |
| `insufficient_abstraction` | The program meets the claim, but no strategy using the current keys and rules can derive it. | `App.result`, `App.missing` |
| `unknown` | At least one execution was cut, unsupported, or outside the silent fragment. No counterexample was found. | Only a diagnostic report |

A wrong reachable result takes priority over an incomplete sibling. An
incomplete traversal never justifies a negative conclusion about the
interface. An invalid project, stale lock, proof rejected by Lean, subprocess
timeout or failed replay is a command error. A completed diagnosis exits
zero, including `incorrect` and `unknown`. Check `status` in the JSON.

## Try a small target

Use the [checkout prerequisites](../README.md#build-the-sdk) and Clang 22.
These commands run from the repository root and use an isolated project.
The driver uses the checkout's build. The generated positive proof can also
be used with the installed SDK.

~~~bash
lake build theseus Theseus.SDK Theseus.Interface.Search
tool="$PWD/.lake/build/bin/theseus"
driver="$PWD/scripts/theseus-interface"
example="$PWD/tests/interface/score"
work=$(mktemp -d)
cp "$example/score.cpp" "$work/"
cd "$work"
compiler=$(command -v clang++-22 || command -v clang++)
python3 - "$compiler" <<'PYTHON'
import json, pathlib, sys
root = pathlib.Path.cwd()
src = str(root / "score.cpp")
entry = dict(directory=str(root), file=src, arguments=[sys.argv[1], "-std=c++20", "-c", src])
(root / "compile_commands.json").write_text(json.dumps([entry]))
PYTHON
"$tool" init
"$tool" inspect --function 'score(int)' --target score
"$tool" generate
cp "$example/Spec.lean" "$example/Rules.lean" verification/score/
"$tool" lock
"$driver" --target score --out missing
"$driver" --target score --mask 1 --out repaired --json
"$driver" --target score --replay repaired
~~~

The first run uses `App.enabled`. Two different results compete for an
identical visible key. The solver selects the sign predicate at cost 1.
`--mask 1` selects tool index 1. Use `--mask none` or a sorted comma-separated
list of indices, e.g. `--mask 0,2`. A mask selects an entire configuration,
so a cheaper alternative may **remove** tools as well as add them.

The command never replaces a project proof. In this new scratch project,
after reviewing the proof and the digest printed by `lock`, install it and
use the ordinary [trust audit](Trust.md).

~~~bash
cp repaired/Proof.lean verification/score/Proof.lean
"$tool" trust --target score --expect-lock "$reviewed_digest"
~~~

Use `--project DIR` to work outside the project, `--expect-lock DIGEST` to
pin the reviewed claim, and `--expect-rules DIGEST` to pin the independently
reviewed SHA-256 of `Rules.lean`. `--out DIR` requires a new directory.
`--replay DIR` repeats discovery with the recorded limits and mask, rechecks
the generated source and compares the files byte for byte. Both commands
require the original project. The report includes the source contract lock,
model identity, rule digest, exact path or shared assignments, and proof
digest when available. Replay operates on the same checkout and toolchain.

## Supply a new claim and library

1. Use `init`, `inspect` and `generate` to select the C++ definition.
2. Follow [Spec.lean](../tests/interface/score/Spec.lean). In namespace
   `App` define a printable type `Input`, a nonempty `inputs : List Input`,
   `start : Input → State` and `expected : Input → Int`. State `Claim p`
   with `Behavior.MustReach` to that final integer, with empty lifetime
   observations. The generated bridge must prove equivalence for **every**
   program. The input list belongs in the reviewed claim. Include all
   arguments, initial memory, stack and entry conditions that matter.
3. Review and lock the claim. Keep [Rules.lean](../tests/interface/score/Rules.lean)
   separate. It imports `Spec` and `Theseus.Interface.Catalog`. Supply
   `names : List String`, `enabled : Mask` and `catalog : Catalog Input`.
   Each mask supplies a natural-number cost and a plan per input. A key
   consists of a decision site and a list of visible integers. Sharing a
   key across calls or branches requires exactly the same answer.
4. `Plan.emit z` proposes the exact result. `Plan.closed` marks an inapplicable
   rule. `Plan.ask k yes no` splits on the policy's answer at `k`. `menu`
   builds a many-way choice as a sequence of binary questions. `Plan.bind`
   allows later decisions to depend on earlier choices. `Cut.advance`
   instead requires **all** permitted machine successors. Use `Cut.library`
   to eliminate those steps before solving. See [the two evaluation orders](../tests/interface/Cuts.lean).
5. Start with small catalogues. The worst case is exponential in the
   number of independent decisions and catalogue dimensions. Machine
   exploration defaults to 256 transitions and 10,000 nodes per input and
   arity 4. `--depth`, `--nodes` and `--arity` change discovery. Complete
   execution evidence is replayed with the observed maximum depth. No
   search bound appears in the statement.

## Reading a result

For an incorrect claim, `path` stores one zero-based successor index for
every step. `choices` lists the fork locations. Following the path in Lean
establishes `Reaches p .all` and a different final integer, UB, failed
assertion or termination. Missing model support cannot be used to certify
a violation. An execution that emits a lifetime event and returns the
right integer is conservatively left open.

For a deficient library, `conflict` contains indices into the reviewed
domain. `conditions` maps them to their residual decision trees. The solver
tries deleting individual rows. The theorem checks that the retained
subset rules out every assignment. The size of this subset need not be
globally minimum. `minimum` is a different certificate. It includes a
positive table and the theorem `App.optimal` excludes all cheaper masks.
Ties are allowed. `App.exhausted` rules out every mask if no repair exists.

**Scope of trust.** The semantic statement and the finite decision problem
are reviewed separately. A library can compute from hidden data even when
its selector sees no fields. A rule that computes the expected answer
itself can make a cost model meaningless. Review the library, price helper
work and freeze it before comparing programs. An arbitrary Lean proof may
exist outside the declared rules. Neither an agent's prompt nor its access
to source files is modeled. Use trusted local projects, as Lean code can
perform I/O. Treat printed search statistics and labels as diagnostics.
Theorems establish the logical conclusions.

## Proof map

- [Exact](../Theseus/Interface/Exact.lean) proves the converse of
  `To.sound` for empty lifetime traces. [Execution](../Theseus/Interface/Execution.lean)
  checks universal evidence and a separate path certificate.
- [Calculus](../Theseus/Interface/Calculus.lean) proves a derivation exists
  exactly when the machine claim holds and the compiled constraints have
  a model. [Decision](../Theseus/Interface/Decision.lean) proves both
  directions of finite search by specialization of a shared key.
- [Cuts](../Theseus/Interface/Cuts.lean) proves cut elimination for this
  fragment. A separate representation theorem permits infinite domains
  given a universal machine proof and coverage of every decision by a
  representative. [Catalog](../Theseus/Interface/Catalog.lean) verifies
  the actual table and the lower bound without rerunning C++ for each mask.
- [Portfolio](../Theseus/Interface/Portfolio.lean) treats arbitrary sets of
  observations and rules. [Trees](../Theseus/Interface/Trees.lean) and
  [Compact](../Theseus/Interface/Compact.lean) cover countably many
  shared decisions under a locality hypothesis. The resulting finite set
  of semantic witnesses can contain infinite runs. The executable focuses
  on finite evidence.
