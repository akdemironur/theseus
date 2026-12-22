# Public selection controller

The [resolver](b1_resolver.md) places [selection](b1_draw.py) after
the public score. Its descriptor omits all future source paths, origins,
digests and approvals. The journal command reads closed metadata.
The external supervisor retains custody over source access.

## Controller protocol

1. Use the reviewed descriptor from `jobs(root,src,reserved)`. Pass `dispatch(root,src,job,binding,seals,prefix,header)` the live `b1_score.check` verdict as `binding`, the four ordered live `b1_seals.check` verdicts as `seals`, and the independently pinned public prefix. The header is the [score handoff](b1_score.md) with command, review, startNs, utcStartNs, prerequisite and previous. Access stays closed until the verified handoff succeeds. The supervisor must call `b1_score.require_dependency(binding,header)` at the actual access boundary. Earlier script, publication and score events carry their original evidence. A recorded public miss remains a miss.
2. Maintain one live session. Ask `session.request()` only while active. Its index, header digest, previous event digest, kind and applicable fields are the sole allowed next action. An inspect or author request names exactly one origin and ordinal. An independently authorized custodian supplies the matching data. Candidate, client and input records use the exact public [selection schema](transfer/selection.md). No proof, import or source preparation is part of this component.
3. Before advancing the journal, seal a packet containing the exact request, observed data, a unique independent evidence digest `proof`, and `startNs endNs utcStartNs utcEndNs userUs systemUs peakKiB`. Keep authenticated records of identity, provenance, eligibility, all failed checks and authorship outside the worker. The packet pin is `b1_coverage.key(packet)`. Retain it independently in observation order and call `session.submit(packet,pin)`. Both clocks must be monotone. An invalid submission locks that session. Preserve it and stop.
4. Decision requests give the exact expected select or reject data. The controller recomputes eligibility in the published reason order. A rejected fingerprint remains in all subsequent exclusion checks. The first eligible candidate closes its category. Fallback authorship requires reaching the end of that category's external list. If the fallback also fails, the status is `exhausted`. All rejections and any preceding selections remain recorded, with no release.
5. The client request follows all seven positive decisions. It binds the precommitted script and ordered two-provider IDs. Eight inputs then follow the published roster order. A separate retain observation binds every ID. No failures, repairs, post-selection substitution or positive-score entries may be appended here. Record all later failures in the downstream first-pass ledger against this unchanged denominator.
6. Obtain independent `Authority(header,steps,approved,journal)`. The external authority must verify each actor and observation, including the separate law review. The ordered packet pins are `steps`. For every retained role, `approved[role]` is exactly `{"candidate": <accepted data>, "inputs": <frozen input data>}` from the separate custodian. For exhaustion this map is empty. `journal` is the independently sealed last event digest. Never issue authority by copying `Session.expected_bindings()` or rehashing an untrusted archive.

## Command and independent check

Require an initially empty direct `root/selection`. The supervised command uses its descriptor environment, checkout root and the canonical journal bytes `wire(session.doc)` as stdin. Here `wire(x)` is ASCII canonical compact sorted JSON plus LF. Retain those exact bytes in `journal.json`, `wire(session.packets)` in `steps.json`, and raw `stdout` and `stderr`. The command runs the existing proposal checker on a completed journal. On a final reject it returns incomplete metadata, with no release. Only full reconstruction can distinguish genuine exhaustion. Keep actual command metering in `finish` with the seven clock and cost fields above. Check the live results against `material(session,authority,finish,review_pin)` and seal the expected `receipt.json` with the actual observation. Never replace observed streams with expected bytes. The supervisor stamp has command, startNs, endNs, exit and sha256. The interval extends from the selection header to the end of the journal command. The outer ledger charges the full selection, including stopped work and any preparation. Per-packet and finish counters are nested.

Use `check(root,src,job,binding,seals,prefix,before,authority)`. The reader rederives each next request and decision, matches every ordinal and external pin, compares the independently approved candidate and input data, checks complete proposals against the existing selection reader and rejects changed bytes or aliases. It carries `revision tree review command observation journal policy lock publication prerequisite stack afterNs utcAfterNs denominator rejected selfAuthored slots` under schema `theseus.b1-selection/1`. Only `status == "checked-selection"` can release preparation. Even a successful metadata command for an exhausted selection must halt the workflow. No result earns blind, transfer or acceptance credit.

For each role, `slots[role]` contains `id candidate inputs source oracle family firstClass frozen extra selfAuthored`. Candidate and inputs are digests of the exact event data, excluding the outer event. Use `verify_role(binding,role,candidate,inputs)` against the custodian's raw metadata. Use `require_dependency(binding,header,role)` for the next command. Here binding is the live selection verdict. Header fields are

- `review` and `command` from the separately authenticated first-pass route
- `startNs` and `utcStartNs` no earlier than `afterNs` and `utcAfterNs`
- `prerequisite = key(binding)`, `previous = binding["journal"]`, `slot = role`
- the exact `candidate` and `inputs` pins in that role

Downstream code must independently verify its own command, actual source and input bytes, opening authority, component classifications, all first attempts, controls, replay and attribution. External attestations must establish exclusivity of openings, actor identities, novelty, no prior visibility, oracle independence, a complete exclusion registry and meaningful fingerprints. Journal consistency alone cannot establish those facts. There is no preparation of real sources here.

## Development checks

```sh
python3 -IB -W error verification/deterministic/test_b1_draw.py -v
```

Eleven tests use invented metadata and temporary synthetic archives.
The public policy and script reads are replaced in memory. The tests
check stale score links, reused evidence, author and family overlap,
rejected-source recurrence, wrong orders, fallback exhaustion, altered
client and input identities, hidden transitions, missing retention,
changed approval, tampered streams, chronology and downstream binding.
The routing test checks the descriptor and ordering on public files.
No trial or transfer result follows from these tests.
