# Can a change to this function fix the program?

Start with a C++ entry point and a few input/output examples. Select the
function bodies that may change. Theseus tries to prove that **no change
inside that boundary** can satisfy all the examples. A single conflicting
pair can rule out arbitrarily long implementations.

## First run

After `theseus init`, `inspect` and `generate`, supply a JSON file. For the
[UTF-8 example](../examples/interface/decoder.cpp) select `accept(int, int)`
as entry point, call the target `gate`, and save the following as `cases.json`.

```json
{"cases":[{"args":[224,128],"expected":0},{"args":[225,128],"expected":1}]}
```

```sh
theseus repairability --target gate --editable in_range --request cases.json --out findings
theseus trust --target gate --bundle findings
```

The arguments are the first two bytes of a three-byte sequence ending in
`80` hex. One order of evaluating the arguments passes `(225,128)` to
`in_range` on the first input. Another passes the same pair on the second.
The first call has to reject and the second has to accept. A replacement
that makes its decision from the two integers cannot meet both obligations.

Use `--json` to inspect the conflicting inputs, branch choices and source
locations. Add `"bound":true` beside `"cases"` to prove a lower bound using
disjoint pairs. The packing algorithm makes no claim to find the largest
such collection. One wrong execution per pair is enough. Different inputs
can require different evaluation orders.

## Derive the answers from C++

Use a reference function already in the target's imported call graph. In
[the three-pixel filter](https://github.com/akdemironur/theseus/tree/master/examples/order), direct application of
the original `blur` defines the intended answer. The caller reads each value
through a shared cursor. The same function is eligible for replacement
inside the caller. The proof keeps the reference in the original program.

```json
{"reference":"blur","permutations":[0,100,200]}
```

For a selected `filter(int, int, int)` target and this request in `reference.json`, run

```sh
theseus repairability --editable blur --request reference.json --out conflict
theseus requirements --editable blur --request reference.json --out bits
```

Alternatively use `{"reference":"blur","inputs":[[0,100,200],[100,0,200]]}`
for explicit argument lists. Choose exactly one of `inputs` and
`permutations`. Seed length is bounded by `--arity` and at most seven.
Duplicate permutations are collapsed. The entry and reference must accept
the same supplied integral argument values, and their results must fit the
entry type. This mode uses scalar observations and unrestricted integer
replies. Other request options, including `cases`, are excluded.

Theseus proposes labels by executing the reference. It requires quiet
normal returns with that value in **every** modeled evaluation order.
Inconclusive exploration or order-dependent answers yield `unknown`.
The public theorem checks the labels, coverage of the seed's permutations
when supplied, and the edit or information claim together. If the original
entry has a concrete numeric mismatch, the checker can include its execution
in the same proof. When all original executions agree, it can instead
include correctness of the original entry. Review `Claim` and `EditClaim`
in the bundle. JSON fields `derivedCases`, `counterexample` and
`originalMatches` summarize these checks.

## What happens after the call

The caller can transform the answer. Theseus handles direct returns and
some signed integer arithmetic without a finite response list. For example,
if one caller computes `2 * repair(2)` and needs 16 while another computes
`repair(2) + 5` and needs 20, the same response must equal both 8 and 15.
The search proposes these equations. The proof checks them for a variable
integer, including the obligation that a successful run avoids overflow.

Keep at least one case for the selected target. Use `"entry":"other"`
on an additional case for another caller in the translation.
Adding `"returns":[0,1]` specifies the **entire** set of permitted answers.
This allows the checker to reason about repeated calls, branching and
interactions between several functions. It splits on every allowed answer
for a particular observation and reuses that answer wherever the observation
recurs. Every losing branch needs an actual failing execution. Removing
that restriction asks a stronger question and can give `unknown`.

For a positive result, `verified_repair`, review the replacement statement
tree in `Spec.lean`. The optional `candidate.cpp` shows how it could look
with positional parameter names. Its hash is pinned to the spec. The proof
checks the tree, including every evaluation order. It does not establish a
translation theorem about the preview. A lookup table can fit examples and
behave differently on all other inputs.

## Buffers, aliases and writes

The entry arguments are integral. Let the entry allocate, fill and release
buffers as in [buffers.cpp](../tests/repairability/memory/buffers.cpp).
For `parse(int)` and editable `payload`, try the following request.

```json
{
  "cases": [{"args":[0],"expected":0}, {"args":[1],"expected":1}],
  "memory": {"regions":[{"arg":0,"count":1}]}
}
```

The first byte is a fixed tag. Increasing `count` to 2 makes the payload
visible too. The repair can now return `arg0[1]`. Regions count elements,
start at signed `offset` (default 0), use zero-based parameter indices, and
default to a single readable cell. Pointers and references to integral
cells are supported. The observation also includes argument values, nulls,
relative offsets in the same allocation, allocation identity relative to
the first alias, generation and phase. `"raw":true` in `memory` uses
absolute block numbers and indices. Out-of-bounds, expired and uninitialized
reads block that path from serving as evidence.

For `inspect(int)` and editable `store`, use a write-only cell and a
readable cell. The two can refer to the very same address.

```json
{
  "cases": [{"args":[0],"expected":77}, {"args":[1],"expected":57}],
  "memory": {"regions":[{"arg":0,"read":false,"write":true},{"arg":1}]},
  "actions": [{"result":7,"writes":[7]}, {"result":5,"writes":[7]}]
}
```

Each action gives a return value and the final contents of each distinct
writable cell in order of first appearance. The model checks the lifetime,
type, bounds and permission to store. The effect cannot change unrelated
cells. Invalid or incomplete effects cannot justify an impossibility proof.
The synthesis templates cover simple cell reads, constants and a single
constant store. An existing body can also be verified unchanged.

## Which declarations need to be editable?

Suppose `job(x)` returns `decode(lower(x))`. In the original program
`lower(x)` returns `x % 2` and `decode(tag)` returns the tag. Ask for
`job(0) = 0` and `job(2) = 1`. Limit the two helpers to replies 0 or 1.

```json
{"cases":[{"args":[0],"expected":0},{"args":[2],"expected":1}],"returns":[0,1]}
```

```sh
theseus localize --editable lower --editable decode --request job.json --out sites
```

The command checks the unchanged program, each helper alone and both
together. Changing only `decode` cannot work. Both calls see 0. Changing
`lower` can work because it sees the original number. The successful
contract carrying `requiredKeys` also proves that every successful
selection of declarations must include `lower`. Review the `Claim` in that
numbered bundle and replay it with `theseus trust --bundle sites/N`, using
the actual directory number reported by the CLI.

The theorem is about which declarations must be **available to edit**
under the stated contract. It cannot identify a unique erroneous source
line or rule out changes to the caller outside the selection. Each subset
has its own call boundary. A larger selection need not preserve the
admissibility conditions of a smaller one. Each omission needs a proof.
If there is no confirmed solution or an unresolved subset omits a key,
the summary cannot declare that key mandatory. The field `complete` indicates whether every subset was decided. An empty summary alone
does not establish that the original program works.

Select up to five declarations for exhaustive subset search. Omit
`--editable` to use all imported functions except the primary entry.
A request with a memory footprint applies that same declaration of
visible cells and allowed effects to each editable function.

## How much more information would suffice?

Run this command with the original UTF-8 cases above, without a finite
response list.

```sh
theseus requirements --target gate --editable in_range --request cases.json --out bits
```

Both decisions can occur for the same visible call, so zero extra bits
cannot work. One extra bit can distinguish the two inputs. The sender
can use the original entry arguments and the visible call. The receiver
can use the visible call and the message. The certificate gives a table
for each side and checks all evaluation orders, including paths that
bypass the edited call. It also proves that every smaller fixed width
fails, for arbitrary encoding and decoding functions.

This analysis covers one scalar entry with direct replies. The message
is sent per call. The theorem concerns a mathematical channel with
integer replies. It does not choose where a C++ implementation could
compute or store the message. In particular, the minimum over a few
examples need not suffice on other inputs. The command returns `unknown`
if it cannot certify both bounds.

## What gets checked

The editable names select declarations in the translation. A replacement
maps names to actual Theseus C++ statement trees. It cannot change a
signature, an unselected body, or the entry arguments. The same body is
used across all calls. The caller steps before and between editable calls
are proved valid for every replacement by the body transfer theorem.

The edit contract is semantic. At reachable calls with identical observations
there must be a common normal response obtainable in the replacement.
The caller's stack and memory are restored except for stated effects and
retired private slots. Hiding those slots must preserve every guaranteed
normal return of the continuation. This excludes implementations relying
on hidden storage or side effects to distinguish calls. This is a condition on a shared
possible response in each context reached under the policy. It imposes no
trace-level restriction on internal reads or alternative outcomes.
A caller that can observe retired private slots, for instance through
the value of a later pointer converted to an integer, may violate the
normalization condition. A certified `"inhabited":true` adds an explicit
body satisfying the edit contract, even though it fails at least one label.
With `null`, the negative theorem remains conditional and the class could
be empty. The disjoint-pair mode does not attempt that extra check. These obligations depend on the chosen
interface. They are independent of the expected labels.

Correctness requires quiet, normal termination at the labeled answer for
every permitted execution of every listed case. Cases are examples supplied
by the user. A certificate rules out a repair for any stronger contract
including those obligations with the same edit restrictions. A successful
repair only covers the reviewed domain.

## Replay and scope

The generated contract lives in a separate bundle. Review `Spec.lean`,
the translated source and the permitted edits before accepting the lock.
Use `--expect-lock DIGEST` on subsequent `verify`, `replay` or `trust`
requests. The original target's specification and lock remain unchanged.
A different lock represents a different question. Only the checked claim
carries the guarantee. Text summaries and search statistics aid review.
The checker replays the actual steps of the proposed witness. Search depth,
node count and arity are discovery limits. An inconclusive search returns
`unknown`. Neither timeout nor unsupported semantics proves impossibility.
