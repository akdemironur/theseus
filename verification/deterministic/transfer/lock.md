# Public Git binding for a proposed selection lock

[selection.py](selection.py) checks the 23 lock values as SHA-256 strings.
[lock.py](lock.py) checks a proposed interpretation of those values
against public Git blobs. Use the same lock map in both checks. The
adjunct never takes the journal or policy as input. **Transfer credit
is zero.** Only synthetic controls have been exercised.

Run the tests from the project root. They mock the Git plan and reader
bytes, and block Git, disk comparison and worktree policy loaders.

```sh
python3 -IB -W error verification/deterministic/transfer/test_lock.py -v
```

## Public review record

Use a direct external JSON file, separate from the Git tree to avoid a
self-reference. The four keys are `schema`, `revision`, `roles` and `lock`.

* The schema is `theseus.transfer.git-lock/1`.
* Copy the commit, tree and source digest of the Git-only
  [B1 plan](../b1_snapshot.py) into `revision` as `commit`, `tree` and
  `sourceSha256`. Add `planSha256`, the SHA-256 of the entire canonical
  plan output including its final newline. The checker independently
  obtains this plan for the current HEAD. A disk receipt cannot stand in.
* Both maps use exactly the names in `selection.LOCK`. Each role names
  a `files` list. The provisional `engine` and `fallback` additionally
  name separate `options` and `evidence` lists for their configuration
  and evidence procedures. Put the decision rule under `adoption`.
  Every list is nonempty, sorted and duplicate free. Use exact public
  paths to nonempty Git blobs. Different roles may share inputs. A change
  of role label or evidence alone cannot distinguish the two paths.
  The sets of implementation or option content hashes must differ.
  Renaming or copying the same blob does not satisfy that requirement.
  The minimum roots in `MINIMUM` cover the public selection reader,
  [matrix](../matrix/plan.json), [panel and meter](../panel/README.md),
  installation descriptors and logic version list.
* For each role and group replace its list by a map from path to the
  complete `source.files[path]` descriptor in the plan. Keep the group
  keys. Call the resulting object `inputs`. The corresponding `lock`
  value is `selection.digest(dict(schema=schema, revision=revision,
  role=role, inputs=inputs))`. This uses compact sorted ASCII JSON
  **without** a final newline. Every lock value binds the full revision,
  including files outside the named groups.

A reviewer must independently obtain `selection.digest(policy["lock"])`
from the externally sealed public policy as `lock_pin`. For that review
the check-only interface is

```sh
python3 -IB -W error verification/deterministic/transfer/lock.py \
  "$absolute_external_review" --lock-sha256 "$lock_pin"
```

After publication, pass the same independent `--lock-sha256 "$lock_pin"`
to [the selection reader](selection.md). The reader recomputes the lock
digest from the policy even if the manifest and journal have new seals.
Both reports must agree on `lockSha256`. A lock digest taken from the
report being checked cannot authenticate that same report.

The checker reads Git objects through the existing roster and matches
the three trusted reader sources to Git. It never opens a listed role
path on disk. It relies on the local Python, Git, repository and readers
being trusted and the revision being public. Independently inspect all
assignments, actual options, permitted examples and dependencies. Path
or byte distinctions need not represent different behavior. This check
cannot establish coverage, execution, authorship, chronology, clean
installation, adoption, independence, eligibility or publication.
Changing both the lock and its independent pin defeats the comparison.
