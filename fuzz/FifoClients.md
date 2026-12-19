# Contract verification of the launch FIFO clients

After building the project, opt in to the byte-identical comparison.

```sh
python3 -B fuzz/fifo_launch.py --frozen
python3 -B fuzz/fifo_launch.py --frozen --point edge-5
EPHYRA_SEED=71024951 EPHYRA_TESTS=1 python3 -B fuzz/fifo_launch.py --direct
```

The first command regenerates all 21 FIFO rows and checks their source,
specification and normalized shape digests against the [comparison
manifest](../verification/draws.tsv) before proof search. They comprise
21 source files and 18 shapes. The second command checks just the last
boundary case, including four histories with different final sizes. A
single random point can similarly be named by its seed and zero-based
index, for example `20261218:0`. The last command uses the same C++
grammar on a separate development seed.

## Inputs to the proof

The [registration](FifoContract.lean) is specific to the launch queue
and thread ABI. Its work belongs to that application. The checked
[selection](FifoOpen.lean) derives the filename and storage capacity from
the imported array declaration and uses [FIFO.extract](../Theseus/Library/Concurrent/FifoExtract.lean)
to recover both worker scripts. The result must pass the original
[FIFO.Entry](../Theseus/Library/Concurrent/FifoEntry.lean), including
the precise declarations, positions, binders and separate output
objects. Changes outside this fixed ABI can fail the check. For a
different public scheduling interface see [the signed worker
example](../docs/Scoped.md).

The [open client](FifoUse.lean) receives one certified queue contract.
`cpp_client` checks for a unique matching contract and applies
[FIFO.verify](../Theseus/Library/Concurrent/FifoClient.lean) using the
derived eligibility and storage bound. No operator list, outcome or
scheduler choice is supplied to that invocation. The [driver](fifo_launch.py)
then links the [new queue implementation](../Theseus/Applications/QueueAPI.lean).
It retains the original safety, race freedom, prefix refinement,
joined-history, cleanup and observation statements. They hold on all
admitted finite executions of the [thread machine](../docs/ThreadMachine.md).
The external start, mutex and join primitives have their modeled
successful behavior. A worker holding the mutex may delay another worker.
No fairness or termination guarantee follows.

## Evidence

The independent witness module retains the launch scheduler and the
bounded kernel-checked sample for each predicted final size. The native
and scheduled observation checks reuse the [launch oracle](proof_fifo.py)
and its [documented schedule domain](Concurrent.md). Complete history-set
comparison only covers the two one-operation workers. Larger cases check
selected schedules. Native runs check membership only.

The driver audits the type and proof closure of every registration,
selection and caller helper. It checks the linked provider and each
finite-path consequence separately and excludes the witness modules from
universal proofs. A new kernel process rechecks the generated modules.
An aliased output is incompatible with the imported main. A witnessed
size refutes its proposed exclusion. Each seed's first case also rejects
missing and ambiguous contracts, modified input bytes and an edited
declaration ID.

Inspect `summary.json` and each case's `input.json`, `result.json`,
C++ and Lean files under the printed directory. Failed rows stay in the
plan. Automatic credit here concerns the contract-only client. The queue
implementation, ABI adapter and concurrent refinement laws are separately
authored proofs.
