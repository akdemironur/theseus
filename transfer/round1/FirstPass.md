# Unassisted proof plan

The [frozen inputs](README.md) were committed at `e589298`. This first plan
tries the supported common invocation with only each public specification.
Its [digest](initial.json) fixes every mathematical statement, binder,
import, proof group and proof body. No generated executable syntax,
method schedule, branch split, local lemma or successful execution enters
the caller proof. An implementation goal packages a single realization
with all four operation laws. The invocation `cpp_verify using link` must
produce that realization and prove the model. This is an intentionally
demanding first measurement. If representation lemmas or other manual
reasoning are needed, count all that work on the assisted attempt.

Each `cpp_client` group elaborates in the absence of implementation
proofs. The link is a separate group that supplies the provider and
uses `Complete.verified`. A failure in a provider blocks the link and
safety. It leaves the client, wrong-answer control and execution witness
independently testable. No open proof alone constitutes first-attempt
credit for the whole case. Deduplicate implementation claims before
reporting library coverage. The plan contains 39 caller attempts and
48 provider applications, with three distinct component interfaces.

## Commands for the first run

Use an empty working directory outside the source tree and a built
checkout with the pinned compiler paths. These are the commands planned
before the first run. Keep outputs, including failures, in separate files
and finish both campaigns before reading their diagnostic logs.

```sh
export LEAN_NUM_THREADS=1 CXX=g++ CLANGXX=clang++-22
work=$(mktemp -d)
v=transfer/round1
meter=scripts/framework_evaluate.py
python3 -B "$v/inputs.py" "$work"
python3 -B "$v/attempt.py" "$work"
python3 -B "$meter" run "$work/attempt" "$work/first"
python3 -B "$meter" check "$work/attempt" "$work/first"
python3 -B "$v/observations.py" run "$work/frozen" "$work/observations"
python3 -B "$v/observations.py" check "$work/frozen" "$work/observations"
```

The unqualified proof check validates the ledger. Use `--complete` to
require every positive result and control. Both observations commands
require every case. Check fixed execution, the empty allocation boundary,
identity and order of every release, complete coalesced search with
10,000 fuel and 1,000,000 nodes, and GCC and Clang with C++20 at O0 and
O2. All observations have independent predictions. A coalesced search
has a distinct label from ordinary depth-first exploration.
