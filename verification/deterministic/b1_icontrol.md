# Rechecking proofs across edits

[Version construction](b1_changes.md) gives four initial environments
and 38 edits. For every edit the [controller](b1_icontrol.py) emits
four separate jobs in the reviewed order. Each starts from the actual
current C++ headers. The direct arm has no candidate input. The span,
declaration and effect arms may propose the prior getter under a new
binding. Each also checks the current getter, the two-read client in
both include orders and the enclosing algorithm or lifetime obligation.

## Which proof is being reused?

[The filter](b1_invalidations.py) recomputes byte positions, declarations,
the ordered rule table and the effective predecessor. A chronological
candidate can refer only to the immediately preceding observation of
the same arm. Independent edits use the original input. Discovery does
not deserialize a proof script. The generated Lean comparison checks
the candidate against the new environment, including the missing lookup
and changed-body challenges. Effective command flags, transitive quote
includes and failed probes remain part of the evidence. The observer
traces reachable declaration owners and dependencies. Five additional
receipt mutations test the data reader separately from the Lean guards.

| Static decision | Jobs | Meaning |
|---|---:|---|
| Reconstruct | 38 | No earlier suggestion |
| Typed candidate | 43 | Requires checked application |
| Changed policy | 18 | Reconsider rule priority |
| Span miss | 18 | Location or text moved |
| Declaration miss | 14 | Changed declaration |
| Stale getter | 14 | Reject the old getter |
| No checked prior | 3 | Cannot transfer an earlier result |
| Stale lifetime | 4 | Changed destructor effect |

[The enclosing proof](b1_enclosing.py) is a separate obligation. An
unchanged getter can coexist with a broken iterator comparison or a
different destructor effect. Count must check signed raw and object
uses separately. Reset must check the null and replacement paths,
slot charges and actual disposition of the target. A broken promise
requires the designated counterexample. Only the two effect jobs for
the added local in Reset receive an extra comparison. Each keeps the
direct proof as well. The chronological comparison uses the actual
moved predecessor. No worker can import the result of another arm.

## Reading a series

Run the supervisor from the pinned project root under `python3 -IB`.
Use `b1_icontrol.approved` with the release, snapshot, plan, review,
review digest and external root. Supply the independently protected
origin request, receipt, input hashes and timer identity described in
[b1_isupport.Trust](b1_isupport.py). Keep the input tree and toolchain
immutable. Execute `b1_isupport.produce` once and authenticate its
stamp. The `prepared` argument of each `b1_icontrol.produce` is the
first result of `b1_isupport.check`. Supply all earlier stamps in order.
Each producer requires a supervisor callback to execute its commands.
Preserve failed attempts independently. The resolver gives no permission
to launch a command.

```python
src, slots, commands, workers = b1_icontrol.approved(
    release, snapshot, plan, review, pin, root)
report = b1_icontrol.check(root, src, slots, commands, pin, auth,
                           setup_stamp, worker_stamps,
                           batches=batches, expected=protected_hashes)
```

This reader reconstructs support before reading any worker, checks the
review identity and charges setup once. `setupBreakdown` explains that
same charge. The [scope reader](b1_icharge.py) requires a protected batch
for setup and each of 152 workers, in order. Its three additive units
are monotonic nanoseconds, cumulative CPU nanoseconds and raw heartbeats
over all descendants. Only the uncovered intervals between child scopes
count towards a parent's exclusive charge. It checks command cuts,
conservation, counter names, event uniqueness and the four required
maintenance charges. Omitting both optional arguments leaves CPU,
heartbeats and semantic counters unresolved. Wall time and peak RSS
cannot recover those measurements.

Setup projects six native units, 39 local modules, 187 project
dependencies, eight top-level closure probes and 135 axiom reports in
61 commands. Nine import views require 151 local objects before
companion files. The full local library stays off worker paths.
The [trace reader](b1_itrace.py) compares each local and project closure
to the transitive graph reconstructed from the source roster. System
and package imports require the authenticated origin for their namespace.
The 152 jobs project 53 seed, 152 current, two comparison and 152 direct
parent layers. Their 5,673 commands include 1,430 native steps, 3,166
proof compilations and 359 each of trace compilations, closure probes and
named replays. These are planned counts.

The downstream observer compares level parameters, exact types and
bodies of duplicate theorem occurrences. A changed reached body, a
duplicate registered or named root, a missing dependency or a count
mismatch rejects the trace. Unused differing copies remain inventoried
and receive no checked-body credit. A dependency graph digest does not
establish term equality.

## Development evidence

Twenty-one current projections reached every decision class. Seven
projected typed candidates, five rejected a stale getter, four rejected
a stale policy and the other five had one case each. The selected proof
work used 143 compilation records, 22 named replays and 22 translation
writes with readback. The probes shared prepared objects. Four steps
had their immediate predecessor among these cases, two compared only
its translation and thirteen used original translations. The remaining
two required no prior translation. A byte-identical policy audit object
could hide a different imported policy. The corrected comparison follows
both source and object dependencies transitively.

Seven enclosing projections added 16 modules and 46 printed reports.
The moved object iterator satisfied the signed count contract. Changing
its comparison with the same signature preserved the pointer client
and returned zero for two matches in the object counterexample. The
five one-field Reset projections used seven null slots, then either
two or three slots on replacement. Six trace projections and two seed
projections checked the dependency reader against real compiler output.
Their observed project and support name sets matched the predicted
sets exactly, with 108 to 162 modules. For that name comparison the
development paths were mapped to the planned view locations. It does
not test installation into those locations.

These checks exercise public inputs. A complete series under protected
origins, per-command measurement, registration of failed attempts and
the paired comparison are still open. They have no assigned speedup
or adoption result.

```sh
v=verification/deterministic
for part in invalidations enclosing icontrol isupport resolver resolver_public
do
  python3 -IB -W error "$v/test_b1_$part.py" -v || exit 1
done
```

These six suites check projections and synthetic records without executing
the projected workers. They include a changed support view, indirect
origin, malformed scope, missing dependency, changed duplicate body,
wrong review and mixed predecessor controls.
