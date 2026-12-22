# Resolving public client laws

The [search tactic](../../../../Theseus/Framework/ClientSearch.lean) is opt-in.
Import `Theseus.Framework.ClientSearch` and register proved public laws with
`attribute [cpp_client_law]`. The [sequence](SequenceLaws.lean) and
[owner](OwnerLaws.lean) files do this for two different interfaces. The
same `cpp_client` syntax is available to an open worker and to an ordinary
Lean theorem. See [two open calls](OpenUses.lean). For example, the
[installation](LinkUses.lean) of the first uses

```lean
cpp_client via PublicUses.transfer from [transferOps, singleStart]
```

This form specifies the open theorem and concrete provider facts. It checks
that each supplied proposition occurs in the resulting proof and rejects
a provider with the same conclusion head as the target. Actual dependency
audits still matter. Head checks alone cannot detect indirect reuse.

## How a proof is built

The tactic filters the registered theorems by the outer constant of the
conclusion. It matches local premises by type and repeats binding because
a later premise may determine an earlier implicit argument. Data can also
come from arguments in local types, their structure fields and list entries.
The whole conclusion must unify. Remaining explicit proof premises become
subgoals. The solver uses further laws, hypotheses, reflexivity, kernel
decision procedures, projection reduction and linear arithmetic. An
unsuccessful branch rolls back assignments. Success requires a fully
instantiated proof. Enable `set_option trace.Theseus.client.search true`
to see choices. The engine contains no library dispatch table.

There are at most 64 rules, 64 binders per law, 68 levels and 256 attempts.
The data search visits five layers with at most 256 terms and 1,024 pool
entries including projections. It allows one non-singleton data choice
per application, up to 64 elements in each inspected list and at most 64
distinct candidates. Unresolved ambiguity between local premises is an
error. [Data tests](RuleData.lean) require two rollbacks to reach the
third entry, reject a disabled entry and check the ambiguity and list
diagnostics. Failure under these bounds says nothing about truth.

## Checking prepared inputs

Use the `ab` output of [the isolated pair](../isolated/README.md#isolating-the-two-library-caller),
the standalone `check-B` directory from [source package verification](../../../../verification/deterministic/packages/README.md)
and the installed Theseus library from the same inputs. Set `out` and
`work` to the respective parent directories. Set `lib` to the library
directory or omit the last argument for `.lake/build/lib/lean`. Use an
absolute output path that does not exist yet. From the repository root run

```bash
bash tests/framework/invoke/search/check.sh "$out/search" "$out/ab" "$work/check-B" "$lib"
```

[The driver](check.sh) checks the saved public objects, module names,
actual resolved paths, trace markers and named kernel acknowledgements.
Inspect `log` for the exact commands and Lean output. Five groups have
5, 15, 4, 2 and 3 named modules. The final group was checked separately
after extracting [the expected recovery event](OwnerExpect.lean), with
the same compiled open proofs. There are 29 module occurrences across
the five groups.

* **Two libraries.** The open worker is byte-identical to the projected
  AB worker. The old `Compose` tactic is excluded. Only the import of the
  shape decoder changes. The open and installed project inventories
  contain 212 and 282 modules. The link retains eight endpoints, result 7,
  19 slots and destruction of 11 before 6. [Six rejection checks](RuleControls.lean)
  remove four separate premises or alter the slot count or order.
  A separate [machine trace](RuleRefutation.lean) rules out the reversed
  history for any result and budget.
* **One library.** The very same compiled tactic proves two open callers
  with four B interface modules available. The actual B installation enters
  scope only at link time. Transfer gives 12 with 15 slots. Recovery gives
  18 with 26 slots and destroys 14 before 6 and 1. The link audit requires
  the relevant rule, setup, providers and entry projection and excludes
  earlier completions. [Eight controls](LinkControls.lean) reject wrong,
  missing, duplicated or unused facts and the wrong open theorem. Both
  reordered positive lists succeed.

The public laws are authored. The AB decoder, public contract, selected
inputs and B setup facts remain part of the proof environment. These
checks isolate the search step. They do not infer the public contracts
or classify an entire library as automatically verified from C++ alone.
