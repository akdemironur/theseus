# Test inventory for the first driver job

[The driver test reader](b1_driver_tests.py) handles the single serial
`driver-tests` reservation before the other waves. At the reviewed
development revision it found 94 files and 842 test methods. This is a
static count. Every subsequently added direct `test_b1_*.py` suite is
also required, along with `test_plain_lake.py`. The independent source
map and physical directory must match. Nested tooling has its own gates.

The inventory after adding [projection checks](b1_checkpoint.md#projection-controls)
contains 107 suites and 967 methods, including nine projection role tests,
nine checkpoint tests and seventeen scaling tests. The inventory counts
methods from their source. The focused checks exercised six of the suites.
The later [outcome checks](b1_complete.md#outcome-decisions) bring the
inventory to 108 suites and 986 methods. Eight focused suites ran 123
tests, including 25 delivery and 14 outcome tests.

## Discovery

The reader parses Python syntax without importing the suites. It checks
the exact launcher, classes, direct test methods, supported mock patches,
order, docstrings and minimum reviewed coverage. Custom discovery hooks,
unsupported decorators and inheritance from a class already containing
tests fail. The six matrix controls are tied to named negative tests.
Their real release and replay evidence still has to be supplied separately.

## Supervised use

1. Use `jobs` for the descriptor. Recheck the source installation and
   Python identity before calling `dispatch`. Keep the ordered command
   list and manifest. Use the supplied environment and a separate
   `tmp-NNN` and `regressions-NNN` per child under `driver-tests`.
2. Capture standard output and standard error separately. Record
   `stdoutSha256`, `stderrSha256`, `startNs`, `endNs`, `userUs`,
   `systemUs`, `peakKiB` and `exit` alongside each descriptor.
   Keep these rows as `events` in the result from `header`. Seal
   `receipt.json` as compact sorted ASCII JSON with one final newline.
3. Supply the external command identity, interval, status and receipt
   digest to `check`. It checks the canonical bytes, files, ordered
   methods, status, total and time fields. A skipped or missing test
   cannot satisfy the reservation. Each method is charged once even
   if two controls refer to it.

## Development checks

```sh
python3 -IB -W error verification/deterministic/test_b1_driver_tests.py -v
```

Eight synthetic cases check discovery and receipt reconstruction.
The first real transcript exposed a missing blank line in the original
fixture and parser. The reader now checks the exact separator. It
accepted all 37 method reports across the driver reader, reconstruction,
tables, seals and checkpoint suites. These five focused checks carry
no full inventory credit.
