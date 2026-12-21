# A finite reference library

The public [stack](stack.hpp) stores two bits in a caller-owned signed
integer. A leading one marks the length, with the top in the low bit.
Zero denotes inactive storage. Opening constructs the empty state.
Two push names select a bit. Each reports success as one and a full
stack as zero. Pop returns a bit or two for underflow. Size observes
without writing. Closing clears any live state. The library has no
class destructor or dynamic allocation. The caller ends the lifetime
of its scalar locals.

The [model](StackModel.lean) supplies seven lists, their encoding, the
operation alphabet, the initial and release effects and a total abstract
transition function. The proof checks distinct codes and keys, signed
ranges and closure, then checks the actual definitions on all 36 rows.
The concrete receiver address, generation, live memory, stack, frame
and continuation remain symbolic. The public result uses ordinary
`RefSpec` and requires canonical scalar storage.

* [StackProvider](StackProvider.lean) uses `cpp_verify finite using link`.
  Each function is selected by its modeled reference signature in the
  imported header. The proof works for every linked program. A branch
  needs a proof of its guard value. A returning nested block must
  unwind the pending statements and leave a scope with no actions.
  Division and remainder require both a nonzero divisor and a
  representable truncated quotient.
* [StackClient](StackClient.lean) uses `cpp_client finite using publicAPI`.
  No header proof or execution witness is imported. The supported
  syntax is one literal local followed by a constructor, direct
  single-reference calls binding their results, a release and an
  integer return expression. The client planner allows up to 64 calls
  after construction, counting release. Each call must admit its
  current model state and meet the physical premises of `Main.call` or
  `Resume.call`. The final scope rule proves that retiring the owned
  blocks preserves the outer scope stack.
* [StackLink](StackLink.lean) uses `cpp_finite_link operations with caller`.
  `BitStack.linked` includes coverage of every header function, actual
  linkage, the implementation, all finite sequences, `VerifiedMain`
  and `NormalResult`. `Provider.prefix` executes any legal finite word
  starting at any represented state. `Provider.owned` composes opening,
  the word and release from one initialized raw cell with room bounded
  by `2^31`. It restores the entire original memory, generation, history
  and caller frame. Results accumulate last first on the value stack.
  This theorem has no bound on the number of calls. It concerns
  concatenated call evaluations. The separate client proves the actual
  main, with one storage local and nine result locals.
* [StackWitness](StackWitness.lean) uses `cpp_finite_witness 1024`
  independently. The client includes a rejected push and an empty
  pop. Decimal positions retain all nine replies, giving 20120111.
  [Controls](StackControls.lean) rule out FIFO order, duplicate codes,
  an unbounded push and an omitted observer. They check division by
  zero and overflow of the quotient for signed remainder in the model.
  [Audit](StackAudit.lean) traverses all imported payloads and checks
  the split between public, implementation and witness dependencies.

## Focused development check

With the project's existing native CLI and dependencies built, run
`bash tests/framework/finite/check.sh "$parent/finite"` from the project
root. Use an absolute output path that does not exist. The script
imports both translations with readback, compiles the open client before
the provider, checks twelve axiom reports and matches all sixteen
kernel acknowledgements. The offline proof path uses no Python.

The first development caller exhausted available resources when reducing
the complete retirement operation to decide a scope fact. It ended with
status 137 after 132.23 seconds and 26,229,368 KiB peak RSS. Replacing the
scope computation with a generic induction over the retired slots let
the unchanged caller compile in 20.24 seconds at 1,407,048 KiB. These
single development observations include different proof machinery.
They establish neither a paired speedup nor a frozen first-pass score.
The new engine code is charged to this example until independent use
qualifies it for shared accounting.
