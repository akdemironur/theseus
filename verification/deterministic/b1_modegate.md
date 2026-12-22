# Generator controls and mode freeze

The [resolver](b1_resolver.md) places the current build before
`generator-controls`. The [mode controller](b1_modes.md) consumes the
checked digest from `mode-freeze`. These two serial reservations can be
planned on partial catalogs. [Dispatch](b1_modegate.py) requires all
sixteen registrations to match the published mode names and kinds.
An incomplete roster or missing controls block both stages.

## Supervisor protocol

The supervisor authenticates all prerequisites from the same run, maintains exclusive custody of inputs and binary artifacts, runs serially, retains failed attempts and charges all actual work. No operation in this module starts a process. Use the same immutable absolute root and approved review digest throughout.

* For `generator-controls` use `context = {"build": buildVerdict}` from `b1_current_build.check`. For `mode-freeze` use `context = {"build": buildVerdict, "previous": controlsStamp, "authority": roster}`. The external roster has fields `schema review revision values endNs` where the schema is `theseus.b1-modegate/1/exclusions` and values are the sorted, deduplicated prior exclusions through the freeze boundary. Authenticate its provenance and completeness independently. The gate only checks scope, order, form and the required public subset via `b1_modes.seal`. Never supply an unopened fresh value or preselected fresh output here.
* `dispatch(root,src,job,review,context,lo)` proposes the one anchor command. The supervisor creates exclusive `root/job["output"]` and `tmp` directories, plus each distinct `EPHYRA_REGRESSIONS_DIR` when specified. Issue exactly the recorded cwd, argv, environment and limits. Record stdout under `log` and separately retain the empty `stderr` file. Use `b1_publicroots.commands` records, one per step, including all descriptor fields unchanged and `startNs endNs peakKiB userUs systemUs exit sha256` with the SHA256 of stdout. Require ordinary completion. The empty stderr digest, exact files, charges and command identities are checked separately.
* For the first gate, after the one offline locked Cargo build, call `after_build(root,src,job,review,context,lo,row)` on its raw command record. The return is `(admission, remainingSteps)`. Seal and write the first object to `admission.json` before authorizing any of the returned commands. The receipt is bound to that build event, the named example artifact, the actual generator and pinned SDK. Preserve the authenticated admission chronology externally. The reader can establish byte agreement but cannot date a file from its contents. No concurrent or later unapproved rebuild is allowed. Leave regressions and unexpected output intact on failure.
* The remaining control steps are public generator, diversity and shrink checks for every registered profile. Checks use the same family rules as the boundary stage. They are paid separately, produce no proof or sample credit, and do not replace the later boundary proofs. The read-only receiver routes the exact retained argv and stdout through the registered coordinate validators. It checks nontrivial shrinking and source diversity, hashes the exact predicted public edge and proof-module texts and checks typed oracle eligibility. It does not attest those proofs.
* For the second gate, the sole step checks the actual resolved Lean search path. Controls are reconstructed again against the sealed first receipt and independently supplied build. Supply all command records in `commands.json`. Store `supervisor(root,src,job,review,context,lo,hi)` as `receipt.json`. Check via `check(root,src,job,review,before,context)` with the externally authenticated `before = {command,startNs,endNs,exit,sha256}` in both stages. `previous` is the generator-controls `before`. The only handoff to the proof-mode controller is the checked freeze verdict's `result.frozen`. Its build and generator-controls fields are the corresponding receipt digests. The opening event is separate.

## Development check

```sh
python3 -IB -W error verification/deterministic/test_b1_modegate.py -v
```

Five synthetic tests exercise 49 command records, the one search
path observation, the handoff, replacement of the generator, altered
times, invalid exclusions, missing profiles and changed command outputs.
They run without starting the external tools. Live Cargo output and
the provenance of exclusions remain separate supervisor obligations.
