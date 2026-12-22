# Inspect a loop before attempting its proof

Use `cpp_inspect_discovery` with a fresh name in a separate Lean module.
Copy the program, exact key, precondition, frame and postcondition from
`cpp_discover`. The command keeps just those inputs and lists the unproved
affine rows. It needs no generated provider namespace.

```lean
import Theseus.Framework.DiscoverInspect
import Development
open Theseus Framework Framework.Buffer Mutable

cpp_inspect_discovery Exact from Examples.program "_Z6stridePii"
  requires (fun xs _ => xs.length ≤ 2147483645)
  modifies allCells
  ensures (fun xs _ a v => a = xs ∧ v = .num xs.length)
  on "exit" from 0 take 2

cpp_explain_discovery wrongEnd from Exact.selected on "exit" 0 within 50
#print wrongEnd.query
#print wrongEnd.vector
#print axioms wrongEnd
```

[The function](development.cpp) increments the cursor by three. The
specification demands exact length. Both exit records concern `i ≤ n`,
once before strengthening and once after it. The first abstract vector
found is `[0,0,1]`. That state is unreachable for an empty input. At
length one, the projected step goes from cursor zero to three. The
[tests](InspectChecks.lean) also check the latter exit vector against the
same row. Allowing up to two extra positions removes both unproved exit
rows. An empty list of such rows gives no proof of correctness.

Use a fresh simple name for each attempt. On success the namespace
contains `selected`, `allowed`, `writes` and `result`. The frame is
type-checked and retained, but it does not participate in arithmetic
projection. The [command](../../../Theseus/Framework/DiscoverInspect.lean)
uses the ordinary selection query and calls the existing
[`#cpp_discovery_rows`](explain.md). Reuse `Exact.selected` to inspect
other phases. Row names are `"entry"`, `"step"` and `"exit"` with
zero-based offsets and a maximum of 32 per listing.

Neither provider replay nor rank search runs. Selection, typing or
listing errors discard the generated declarations. Unsupported input
shapes can fail before any row is available. [The audit](InspectAudit.lean)
checks selection failure, namespace protection, a bad frame, an oversized
listing and independence of the certificates from the provider and search.
Only the underlying abstract implication is refuted. Certifying an
execution of the imported C++ body requires a separate execution proof.
[Refuting the exact-length contract](concrete.md) checks this call at
length one and derives the negation of the operational contract.
