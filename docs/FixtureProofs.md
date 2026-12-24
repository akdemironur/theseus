# Placement, rollback and retry in the translated programs

The four [C++ inputs](../tests/fixtures/lifetime) use the ordinary frontend.
The proofs concern [the resulting core programs](../Theseus/FixturePrograms.lean)
under `Step p .all`. They assume the translation and the C++20 interpretation
described below. No execution of a host C++ binary supplies proof evidence.

## Reproduction and trust

From the repository root, run

```sh
lake build theseus Theseus
python3 scripts/fixtures.py
python3 tests/fixtures.py
for f in tests/fixtures/lifetime/*.cpp; do echo "$f"; .lake/build/bin/theseus --all "$f"; done
```

[The Lean importer](../scripts/fixtures.lean) calls `Theseus.loadProgram`,
the same function as the CLI. [The generator](../scripts/fixtures.py)
alpha-renames opaque Clang declaration IDs consistently in order of first
appearance in each program. It preserves field identity, constructor spelling,
all implicit casts, receiver and parameter bindings, source locations and
exception specifications. It also compacts the pretty-printer layout.
The default command compares the generated file against a fresh translation
and checks that a second translation agrees after just ID renaming.
It then passes four equality proofs to Lean through standard input. Each
proof uses `rfl` to compare a built `Program` constant with the freshly
printed program after just the ID substitution. This second check bypasses
the generator's layout and syntax rewrites. Use
`python3 scripts/fixtures.py --write` only to refresh the generated file,
then rebuild to check the certificates. Changing the Clang version or the
source positions can change the translation. Review any such diff.

Clang, the JSON frontend, the pretty printer and the script that substitutes
declaration IDs are trusted for the link from source to Lean syntax. The
Lean kernel checks equality after renaming and the claims about the constants.
The [CLI test](../tests/fixtures.py)
independently checks the modeled results with the original IDs.
**Keep gap.cpp model-only.**

## What the proofs distinguish

| Program | Core checker | Complete modeled outcomes | Marker tags at actual dispatch |
| --- | --- | --- | --- |
| retry | accepted | 123 or 1425 | 1, 2, 3 or 1, 4, 2, 5 |
| ordered | accepted | 123 | 1, 2, 3 |
| escape | accepted | 123 or termination during unwinding | 1, 2, 3 or 1, 4 |
| gap | rejected | 123 or destruction outside its lifetime | 1, 2, 3 or 1, 4, 2 |

[FixtureAdmissions](../Theseus/FixtureAdmissions.lean) imports
`retry_accepted`, `ordered_accepted` and `escape_accepted` and proves
`gap_rejected`. Each positive application separately discharges the syntax
screen and the local verifier. [FixtureReduction](../Theseus/FixtureReduction.lean)
forces the outer constructors of the state before checking a successor.
`reduce_eq_ground` proves equality with the original verifier by induction.
This helps the kernel share intermediate expressions. No expected word or
outcome is supplied to prove acceptance.

[FixtureSafety](../Theseus/FixtureSafety.lean) specializes
`CoreLife.lifetime_safety` to all three positive cases through
`retry_verified`, `ordered_verified` and `escape_verified`. The field
`Verified.extend` retains the supplied observations, gives safety at that
cut and all legal successors, and constructs an extension to one of the
exact predictions. `admitted_choices` pairs admission with both distinct
ledger histories. `retry_fork` identifies a common reachable state and
two distinct legal successors on those histories, with continuations
to different outcomes. Independently of the syntax screen, `gap_unsafe`
uses the actual modeled UB witness to refute admission.

[FixtureLifetime](../Theseus/FixtureLifetime.lean) locates the step
that computes the address of the tag for `saved`. At that cut the
pointer is on the operand stack. `retry_both`, `ordered_both` and
`escape_both` recover both live trees, their Branch, Gate and Marker
obligations, and the y-before-x order in the actual scope stack.
`Accepted.guarantees` transfers this order to dispatch on normal
continuations and supplies the complete replacement protocol for x.
The escaping path has the same initial obligations.

The independent [exact-set proofs](../Theseus/FixtureResults.lean) compare
observations of genuine transitions with the [predicted words](../Theseus/FixtureWords.lean).
Each program has an `_exact` theorem over `Fixture.Walk`, a `_ledger` theorem
over `Ledger.Walk` and an `_outcomes` theorem over `OutcomeOf`. All are
equivalences. For example, in namespace `Theseus.Fixture`,

```lean
theorem retry_exact (w : List Fact) (o : Outcome) :
    Walk retry (initial retry) w (.final o) ↔
      (w = straight true ∧ o = .normal 123) ∨ (w = repaired ∧ o = .normal 1425)

theorem retry_outcomes (o : Outcome) :
    OutcomeOf retry o ↔ o = .normal 123 ∨ o = .normal 1425
```

* `retry_choices` exhibits both argument orders with different cleanup
  histories. The observer uses the two argument indices in the constructor
  instruction and the values returned by `gather`. The position of the
  independent reference argument is immaterial to this observation.
* `retry_before_throw`, `escape_before_throw` and `gap_before_throw` split
  each failed branch at two actual steps. As Branch adopts its Marker
  (field `d9`), the Marker is live in generation 1 and a load of its tag
  (field `d3`) returns 4. A later step throws 7 from Gate. The
  [access proof](../Theseus/FixtureAccess.lean) retains the intervening
  steps and the full observation word. It reads the tag at adoption
  independently of the later destructor dispatch and numeric log.
* `retry_entries` projects only addresses and generations of destructor
  entries. Let `X(g)` denote Root, Branch, Gate and Marker of x in that
  order in generation g, and similarly for y. The sequences are
  `X(0), Y(0), X(1)` and `X(0), x.marker(1), Y(0), X(2)`. The first Root
  call is explicit. No failed Gate, Branch or Root destructor enters.
  Both words use the same original root registrations, x then y.
* `retry_pointer`, `ordered_pointer` and `escape_pointer` identify
  [the conversion step](../Theseus/FixtureAccess.lean). At that step
  `alias` and x identify one live root, and the stored pointer, selected
  nested field and glvalue on the operand stack have the same address.
  The live tag and root generations agree. The resulting number is 3
  in generation 1 or 5 in generation 2. The pointer has the address
  recorded before explicit destruction. The source location selects
  the conversion of `*saved` independently of which operand of `!=` runs first.
* `escape_stop` recovers an actual throw step with operand 8 directly to
  `terminated "exception escaped cleanup during unwinding"`. The last
  destructor entered is the tag-4 Marker. The handler and y never run.
* `gap_outcomes` includes the exact diagnostic
  `tests/fixtures/lifetime/gap.cpp:38:11: destruction outside its lifetime`.
  The unrepaired word ends after y's ordinary cleanup.

[FixtureCheck](../Theseus/FixtureCheck.lean) proves coverage from
`successors_complete` and witnesses from `successors_sound`.
`Walk.erase` and `of_ledger` transfer the claims in both directions.
The [closed certificates](../Theseus/FixtureCertificates.lean) use
`decide +kernel` with depth 1000 and arity 3. A cutoff fails the universal
check. The same depth suffices for the closed admission proofs.
The general safety and termination proofs do not depend on these budgets,
fixture coordinates, observation probes or predictions.

## C++20 interpretation

* Under N4861 [expr.call/8](https://timsong-cpp.github.io/cppwp/n4861/expr.call#8)
  the two parameter initializations can occur in either order, each
  including the increment. They supply (3,4) or (4,3). For `ordered.cpp`,
  [dcl.init.list/4](https://timsong-cpp.github.io/cppwp/n4861/dcl.init.list#4)
  forces (3,4).
* [class.dtor/14](https://timsong-cpp.github.io/cppwp/n4861/class.dtor#14)
  places member destruction after the enclosing body and reverses completion
  order. On failed initialization, [except.ctor/3](https://timsong-cpp.github.io/cppwp/n4861/except.ctor#3)
  accounts for the completed Marker. A destructor exception escaping this
  cleanup leads to termination without further unwinding under
  [except.terminate](https://timsong-cpp.github.io/cppwp/n4861/except.terminate).
* Theseus interprets [stmt.jump/2](https://timsong-cpp.github.io/cppwp/n4861/stmt.jump#2)
  together with [basic.life/7–9](https://timsong-cpp.github.io/cppwp/n4861/basic.life#7)
  by retaining x's original lexical action through reuse. Publication
  changes its target generation in place. Adding a new action would
  incorrectly move x ahead of y. The model retains storage addresses
  through failed attempts and applies transparent replacement recursively
  on successful same-type construction of corresponding ordinary members.
  The gap allows selecting storage for placement. It confers no permission
  to read a dead field. The results do not address general provenance,
  overlapping subobjects, const complete objects or other types of overlay.
