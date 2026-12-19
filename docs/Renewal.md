# Replacing a complete local integer

Import `Theseus.Framework.RenewalMode` and the native translation.
Select a function, a statement in its block, and the placement expression
inside that statement. For [the alias example](../tests/framework/renew.cpp)
with a translation named `program`, the fourth statement is the replacement.

```lean
open Theseus Logic Logic.Indexed Framework Iris Iris.BI
local bi (IProp CppGF)

def fn := cpp_select% (definition program "main")
def selected := cpp_select% (Position.placement (cpp_select% (fn.position 3)))

theorem sameValue {γ : GName} {m : Memory} {id : String} {a : Addr}
    {b : Block} {F : Assertion}
    (slot : Memory.IntSlot m id a b)
    (binding : m.lookup selected.name = .ok (.loc a))
    (phase : b.phase = .live) :
    Renewal.Proves selected γ m id a b.generation (.num 41)
      iprop(F ∗ owner γ a.block .auto .int 1 ∗ cell γ a b.generation .int .live (.num 41))
      iprop(cell γ a (b.generation+1) .int .live (.num 41) ∗ F ∗ owner γ a.block .auto .int 1) := by
  cpp_vc_renew slot
```

`Renewal.Proves` is an open `Indexed.Expression` at the actual expression.
The selector accepts a placement expression statement or a single declaration
with a placement initializer. For a declaration the caller has already
reserved the declaration's destination before the expression runs. The proof
takes an arbitrary continuation and stack. It returns the same address and
an empty observation word in the named-destructor event projection.

The designated object must be a complete automatic `int`. The selected
name may be a reference, but it must resolve to the same address as the
owner. A live or explicitly ended object can be replaced. Its cell ticket
changes first to the reserved phase at the next generation. The initializer
runs in that gap. The previous value cannot be read there. Publication
returns a live cell and preserves the allocation ticket and the caller's
remaining frame. `Renewal.Published.frame` gives unchanged scopes, block
count and every other block. `Renewal.Published.stale` proves that the
previous ticket would contradict the resulting heap even if both values
are 41.

A literal and absent initialization are automatic. Without an initializer,
supply `.uninit` in the claim. The object becomes live and a read still
requires a first write. For other expressions, prove `Initializes.number`
by an all-choice evaluation that leaves the reserved memory unchanged.
Throwing and memory-changing initializers require additional rules.

Use `cpp_report` to inspect the remaining conditions. In particular,
`renew.take` needs the old cell in the input, `renew.restore` needs a new
cell and the exact frame, `renew.ready` excludes an already reserved
object and `renew.prepare` describes the initializer with the reservation
fact in scope. Given an expected value `w` and `expected : w = .num 41`,
resume just the last condition using

```lean
  cpp_replay "renew.prepare" =>
    rw [expected]
    exact Renewal.Initializes.number (evalIndex rfl)
```

## Checks

After the native CLI, `Theseus.Library.Execution` and
`Theseus.Framework.RenewalMode` are built, run these from the checkout.

```sh
python3 -B fuzz/renewals.py --fixture
EPHYRA_SEED=71024107 EPHYRA_TESTS=2 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential scalar_replacement -- --exact --nocapture
EPHYRA_SEED=71024107 EPHYRA_TESTS=2 cargo test --manifest-path fuzz/Cargo.toml --locked --test differential reference_placement -- --exact --nocapture
EPHYRA_SEED=71024117 EPHYRA_TESTS=1 python3 -B fuzz/renewals.py --boundaries
EPHYRA_REPLAY=71024117:0 EPHYRA_TESTS=0 python3 -B fuzz/renewals.py
```

Only the first command belongs in the deterministic suite. It tests the
alias example, [explicit destruction](../examples/replacement.cpp)
and [vacuous initialization](../examples/placement_default.cpp).
The opt-in generator reuses the bounded `effect_clients` tuple stream.
Its four forms choose live or ended and direct or alias selection.
Other components vary values, declaration order, parentheses or braces,
names and layout. An independent scalar and a saved pointer survive
the replacement. The expected observation adds the replacement value
twice to the independent scalar. The driver requires exact model results
and checks four native runs on each generated case.

Each case uses a separate [entry witness](../tests/framework/RenewalEntry.lean).
It proves the machine can reach the expression with that exact prior
phase and payload, then allocates an empty ghost inventory and issues
the distinct owner and element keys. A second witness reaches the claimed
outcome. The open expression proof imports neither witness. The test also
replays an incomplete initializer proof, checks the dependency and axiom
reports, and checks six rejected claims. Removing the element yields
`renew.take`, while a reserved object yields `renew.ready`. The other
four leave `renew.restore`. One asks for the old generation. The other
three preserve the new element and change just the allocation ticket.
They demand a ticket without supplying it, discard a supplied ticket or
demand two copies. Both the driver and the clean reader check the
ticket counts on each side of the entailment. Only the stale permission
has a separate contradiction proof. A residual goal by itself shows
the limits of the tactic. These tests receive no body or client credit.
