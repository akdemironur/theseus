# Read back the choice probes

Use [check.py](check.py) after the four public [choice probes](probe.py)
finish. Keep the workspace, compiled dependencies and records at their
original absolute paths. Use a separate directory for the report.

* `out` contains `Count-resolve-01`, `Count-reuse-01`,
  `Reset-resolve-01` and `Reset-reuse-01`. Each directory is an unmodified
  probe output.
* `consumer_path` is the absolute, colon-separated `LEAN_PATH` saved by the
  caller before the consumer started. Supply the independently expected
  value, including Lake's package, project and toolchain roots in order.
  For example, when running inside the same prepared Lake environment,
  set `consumer_path=$LEAN_PATH`. It must include the directories containing
  `Measured.olean`, `CommandCost.olean` and the other proof inputs. Support
  modules can share directories. A second copy must agree byte for byte.
* `review` is an existing separate directory. Use Python 3.10 or later from
  the repository root. For a non-default toolchain location add
  `--prefix "$lean_prefix"` to each command.

```bash
set -eu
reader=verification/deterministic/choice
python3 -I -B "$reader/check.py" "$out" --lean-path "$consumer_path" > "$review/portable.json"
python3 -I -B "$reader/test.py" "$out" --lean-path "$consumer_path"
python3 -I -B "$reader/check.py" "$out" --lean-path "$consumer_path" \
  --against "$review/portable.json" > /dev/null
```

The explicit path mode works without timing wrappers or a particular
evidence tree. A wrapper set, if present, must be complete. Missing outer
timings and instrument build records appear as `null`. The wrapper-only
test skips when no such records exist. The original development review
omits `--lean-path` and requires the recorded directories, build signatures,
commands and time reports. Both modes compare the current source revision
and module bytes with the available pins. `--against` also compares retained
hashes of the outputs observed by this reader.

Each pair differs only at the decision in the consumer. The reader checks
the parent, observer, axiom output, kernel labels, intervals, choice order,
audit template and both module acknowledgements. The tests change the
inputs in memory. Reading logs cannot independently establish which
executable ran, bind previously unpinned outputs to a past process or
replace a fresh kernel check. `resolveMinusReuse` covers two measured
commands per arm. Validation, dependency discovery and receipt replay
are included in elaboration. These four observations supply no paired
clean and warm Lake medians.
