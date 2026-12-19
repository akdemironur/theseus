# Opt-in search clients

Build the native importer and the two proof imports first. From the repository
root, the following commands run a replay and a fresh draw, then the eight edge
inputs. Each input has a direct and a guarded caller.

```sh
lake build theseus Theseus.Applications.SeekClient.Interface Theseus.Applications.Seek.Implementation
export THESEUS="$PWD/.lake/build/bin/theseus" CXX=g++ CLANGXX=clang++-22
EPHYRA_TESTS=1 EPHYRA_REPLAY=470301:0 EPHYRA_SEED=470307 python3 -B -u fuzz/search_clients.py --controls
EPHYRA_TESTS=0 python3 -B -u fuzz/search_clients.py --boundaries
```

The script prints its retained work directory. Choose a durable parent with
`TMPDIR`. The summary records all failures including compilation and timeouts.
Each record includes the generated case, search model, costs, input and program
digests, import and proof commands, axiom checks, native results and exploration
status. `--controls` checks diagnostic rejection of the wrong result, a mismatched
capacity dictionary and two eligible dictionaries. Every case also checks stale
selection rejection. Failed or incomplete execution checks fail the command.

The model scans the selected half-open interval and separately counts comparisons,
reads and advances. The two iterators must agree. In the guarded variant a nonzero
probe returns a different literal, while zero leads to the other implementation.
The proof checks the proposed charge and builds a caller using `cpp_client` before
any implementation proof is imported. Linking then yields finite-prefix safety.
The execution comparison uses the existing search budget of 10 million nodes
and fuel 2000 with no coalescing, plus GCC and Clang at both optimization levels.
These comparisons do not discharge any Lean obligation.

A pilot used the general default of 500,000 nodes. The full signed four-element
miss at edge 3 cut off, with fixed and native results all 4. This also occurred
after shrinking the typed case from `(3,228,104)` to `(3,0,104)`. Both were
complete at the established search budget. The initial run remains incomplete
and is excluded from completed proof counts.
