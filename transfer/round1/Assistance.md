# Assisted implementation proofs

Start with the [original results](InitialResults.md). The unassisted
provider attempt supplies no representation. The proofs here expose the
actual work to establish all four laws and use them across arbitrary
finite call prefixes. The destructor law includes full reclamation of the
remaining owned blocks. The slot bound is cumulative. Destruction does
not reset the append-only counter. Allocation requires available storage
on the supported success path.

* [RecordPair](assisted/record/RecordBody.lean) packages one record, the
  live member array and two cells. The write branch first saves the
  previous leader, then updates it. Ties and smaller offers preserve both
  cells. The constructor proof initializes both elements before publishing
  the lifetime. The destructor retires the complete footprint.
* [Lag](assisted/lag/LagBody.lean) keeps two optional, ordered allocation
  identities. A sample allocates before eviction, retires the oldest
  when present and transfers the newer identity. Both member pointers
  are initialized before any call. Cleanup releases both surviving
  allocations in field order.
* [Ticket](assisted/ticket/TicketBody.lean) proves positive replacement
  through a fresh local, cancellation at zero and preservation for negative
  input. Its const query uses the same pointer observation rule as Lag.
  All three paths return the resources for the resulting public state.

Each module ending in `Body` has two theorems. The first has the exact
frozen existential type, including the arbitrary linked program. The
second uses the same realization for every admissible list of actual
source statements. [The fold](../../Theseus/Framework/Automatic/Series.lean)
checks the receiver, method, argument form, state preconditions and
space. The suffix proof can use the resulting model, exact next slot
and cleanup contract. The transfer cases still use the original
`cpp_client` invocation.

The assisted proofs include manual implementation details. For instance,
RecordStart describes constructor continuations, LagState supplies the
target record layout, and TicketBranch proves the behavior of a braced
branch. These modules use the real translated declarations and proof
rules. They contain application-specific symbolic execution and are
charged as **interactive**. The [shared modules](assisted/shared)
are also charged. They implement pointer allocation, member access
and observation laws once for both dynamic providers. No provider
is imported into an open caller. Paired applications use the same source
files for the two implementations against the umbrella header.

The prepared plan has 906 groups for the 39 original programs. Its group
digest is `89123dafdee773afe569aac66850870f47ccedd5427cad322cff3c3db8a07cb3`
and proof digest is `8bb3c45902753c159a02a7696d39c30bc30e74bb175c7d8d4e63c7522c046c7c`.
The 33 distinct implementation files total 3,259 lines and 46,811 tokens.
Counting physical copies across the cases charges 585 files and 808,836
tokens. Charging every provider closure independently counts the shared
modules twice on combined cases, giving 612 files and 847,509 tokens.
These are new tasks, outside the fixed reduction denominator.

## Development result

**All 39 programs linked with assistance.** The
[measured results](assisted-results.json) keep the initial attempts and
the assisted completions separate. On the original engine 17 open callers
passed. The [unchanged recheck](Recheck.md) passed 36. Neither run
established an implementation. After supplying the providers and marking
the method binders as potentially unused, all 39 open callers, links,
safety results, witnesses and 39 wrong-result controls passed. None earned
first-attempt credit. Both plans spend 2,820 tokens on caller statements
and 156 on the invocations. The assisted plan adds the implementation work
above. The original [native and search observations](InitialResults.md)
remain separate and unchanged.

| Family | Open callers | Complete | Seconds summed across stages | Median per case | Maximum per case |
|---|---:|---:|---:|---:|---:|
| RecordPair | 10 | 10 | 800.15 | 79.60 | 87.84 |
| Lag | 10 | 10 | 1,338.89 | 130.02 | 151.22 |
| Ticket | 10 | 10 | 1,253.06 | 125.21 | 134.80 |
| Combined | 9 | 9 | 1,769.72 | 193.29 | 208.94 |

The evaluator recorded 867 passing groups and 39 matched controls. It
replayed all 867 positive groups. The 537 helper groups alone consumed
3,121.68 of 5,161.83 measured stage seconds. They are rechecked against
the imports of each distinct program. Peak measured stage RSS was
1,876,312 KiB. The development run used one Lean worker, 25 million
heartbeats per command and 240 seconds per stage. Other jobs ran
concurrently. These timings are separate from clean serial acceptance.

The proof engine and CLI matched `b5722f8` before the sibling diagnostic
change. The provider files match `7e32790`. The reader at `973f066`
recomputed the costs. A second read with subprocesses disabled checked
the raw evidence. The [acceptance stage](../../scripts/framework_accept_round1.py)
compares each case, proof input, stage count and charge with this archive
while measuring the frozen v2 build independently.

## Checking assistance

Keep the original selection and attempts in the same work directory.
The current checkout needs the public assisted provider sources and a
matching built engine. The controls below reconstruct and mutate plans
in a temporary directory. They never invoke a compiler or run a proof.

```sh
v=transfer/round1
python3 -B "$v/test_assessed.py"
```

After the first proof run, create the linked plan and run it once.
Each writing command requires a fresh output path. The last two commands
write and then check a separate attribution report.

```sh
python3 -B "$v/assist.py" "$work"
python3 -B scripts/framework_evaluate.py run "$work/assisted-plan" "$work/assisted" --complete
python3 -B scripts/framework_evaluate.py check "$work/assisted-plan" "$work/assisted" --complete
python3 -B "$v/assessed.py" "$work" "$work/assessed.json"
python3 -B "$v/assessed.py" "$work" "$work/assessed.json" --check
```

The report checks the first archive against the original engine receipt
and the published invocation and outcomes. It validates the assisted run
against the current engine, including proof, import, audit and replay
ledgers. All 39 cases and all 48 implementation claims must be present.
Every positive assisted group must pass. Every negative control must leave
the prescribed single false equality. The only permitted caller edits
prefix all operation and observer binders with an underscore. Every
non-provider proof and source is otherwise byte-identical to the first
attempt. Each body and helper is charged as interactive. A direct public
call in the assisted round receives zero first-attempt credit.

The report splits timing, memory, profiles and artifacts by family and
role. Timings include only stages that ran. Blocked groups remain in the
denominator. `providers.case_files` charges every physical provider file
once per case. `providers.claim_files` charges the complete local import
closure for each implementation claim. A shared module contributes twice
to this latter measure in a paired case. Each measure also gives the
number of byte-distinct files and their line and token counts. The checker
requires each public provider module to occur in the appropriate body
import closure. This detects unreachable helper modules. It does not
establish that every declaration in an imported module was necessary.
The evaluator's separate term audits check the actual proofs. Native
observations remain in the original observation ledger.
