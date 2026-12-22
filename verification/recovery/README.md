# Local replay recovery

This optional launcher resumes an existing [v2 continuation](../continuation/README.md)
at revision `646c981695e914c96395bf8e974896cfde3aa23e`. It can save repeated
inventory scans when different cases exceed their initial process group
memory reservations. Use it after diagnosing a replay RSS stop. Confirm the
prior writer has exited, preserve the entire evidence directory and use the
same environment as the original run. Run these commands in the original
checkout. The launcher checks that the recorded revision is an ancestor
of the commit that supplied the launcher. For a new run, follow the
[verification procedure](../../docs/FrameworkAcceptance.md#start-and-resume).

```bash
python3 -I -B -W error verification/recovery/test_resume.py
python3 -I -B verification/recovery/resume.py "$out" "$dest" --reader "$reader" \
  --workers 6 --campaign-workers 4 --extension-workers 2
python3 -I -B verification/continuation/runner.py check "$out" "$dest" --reader "$reader"
```

Keep the transcript. It identifies the committed launcher separately from the
v2 verifier and records receipt hits and publication time for each pass. The
original v2 resume command also works before and after a recovery pass.

The launcher takes both v2 locks, starts the same supervisor and validates the
prefix with its exact reader. It calls the v2 coordinator under those locks.
Only a drained replay pool with a newly recorded first RSS failure can trigger
an internal retry. The scheduler must account for every worker, including
successful siblings and queued requests. A timeout, signal, failed proof,
rejected artifact, mixed failure or second RSS stop returns an error.

The failed attempt remains sealed. Reopening the v2 journal validates its
history. Each retry runs the original group reader on all prior successes in
the group. The next attempt uses the same v2 reservation of 12 GiB for the
failed worker that an ordinary restart would use. Case selection, proof and
kernel limits, command construction, admission checks and merge stay inside
the v2 implementation.

The launcher can finish independent groups only up to the next aggregate.
It then returns to the v2 coordinator with a newly opened journal and the
original prefix. That coordinator must validate all prior outputs before
passing either aggregate. Only its complete result can be published. At most
two such recovery passes are possible, one per replay arm. A single process
shares the original in-memory file digest cache with its inode, device, mode,
size and time checks. Independent readback starts in a separate process with
an empty cache and requires all v2 receipts and exact coverage. This launcher
cannot certify completion or repair stale evidence.
