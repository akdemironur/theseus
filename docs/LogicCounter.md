# Verify a client of a private field

[The C++ translation unit](../tests/fixtures/logic/counter.cpp)
defines a class with a private `int value`. The free function `advance`
takes a reference, calls `inc` twice and returns `read()`. Its proof
uses the two public contracts. The linked proof of `main` owns two objects
and lends only the first to `advance`.

## Reproduce the checks

From the repository root run

```sh
lake build Theseus.Logic.CounterClient Theseus.Logic.CounterMain
lake env lean Theseus/Logic/CounterClient.lean
lake env lean Theseus/Logic/CounterMain.lean
lake build Theseus.Logic.CounterLink Theseus.Logic.Results
printf '%s\n' 'import Theseus.Logic.Results' 'open Theseus.Logic' \
  '#check Counter.advance_framed' '#print axioms counter_verified' \
  '#check counter_exact' | lake env lean --stdin
```

The first two modules elaborate without any constructor, increment or
read proof. [The dependency check](../tests/LogicDependencies.lean)
checks the import graph and the constants used by the proofs. The full
translation checks are described in [LogicFixtures](LogicFixtures.md).

## The abstract client

[CounterAPI](../Theseus/Logic/CounterAPI.lean) is exported by
`import Theseus.Logic`. In namespace `Theseus.Logic`, an `Object.View`
supplies a logical address, a spatial predicate `own γ n` and an abstract
family of stores `image n`. Binding the reference uses the address and
proof that the object is live and addressable. The family specifies
which store the live caller receives back. No field name or field offset
is required to state the method contracts.

[CounterClient](../Theseus/Logic/CounterClient.lean) proves

```lean
theorem advance_client {c : Object.View}
    (bump : IncSpec counter c) (get : ReadSpec counter c) :
    AdvanceSpec counter c
```

Here and below the class declarations are in `Theseus.Logic.Counter`.
The checked client imports only `Theseus.Logic` and the translations.
After introducing `n`, `lo : Fits n` and `hi : Fits (n+2)`, its proof is

```lean
  have mid : Fits (n+1) := by cpp_range
  cpp_object_function
  cpp_method (bump n lo mid)
  cpp_method (bump (n+1) mid (by cpp_range))
  rw [show n+1+1 = n+2 by omega]
  cpp_method (get (n+2) hi)
```

`cpp_object_function` applies `Object.function`, checking lookup, the
reference parameter and the actual translated block. `cpp_method` applies
`Object.method_then` to a discarded call or `Object.return_method` to a
returned call. The latter handles the implicit const conversion and both
scope exits. The tactic checks the receiver slot budget. The user
supplies each operation specification and its arithmetic bounds. These
rules work for one record reference parameter and a sequence of nullary
method calls ending in an integer return.

## Representing and constructing the object

[CounterModel](../Theseus/Logic/CounterModel.lean) instantiates the view.
A `Site` allows arbitrary distinct, nonzero root and field block indices,
an arbitrary generation and unrelated caller blocks. It describes a
candidate receiver with addressable storage. A `Site` by itself gives no
class, field binding or generation agreement. The representation supplies
these through `Site.Header` for the live automatic object and `point` for
the single initialized integer member at offset zero, at the same
generation. `CounterRep.exclusive` rules out two owners.

The header and lexical cleanup live in the concrete store. The Iris
permission map tracks the mutable member. `representation` derives the
actual header, field lookup, `HasInt` facts and load from the view's
world and predicate. Both method proofs extract the header with
`Triple.inspect` before entering the method. For a framed object,
`access` requires proof that its header slot in the current store still
matches the original view. `Main.same_object` transports the predicate
when the store grows and this slot is unchanged.

[CounterAllocation](../Theseus/Logic/CounterAllocation.lean) states
`CtorSpec` for a fresh declaration, an argument expression evaluating
to a representable integer without changing the store, and room for
four slots. [CounterConstruction](../Theseus/Logic/CounterConstruction.lean)
checks reservation, record layout, constructor dispatch and parameter
binding. [CounterConstructor](../Theseus/Logic/CounterConstructor.lean)
proves `ctor_spec : CtorSpec`. The constructor initializes the private
member from the parameter, retires both the parameter and receiver,
registers the implicit cleanup and issues the field permission.

[CounterMethods](../Theseus/Logic/CounterMethods.lean) proves

```lean
theorem inc_spec (c : Site) : IncSpec counter c.view
theorem read_spec (c : Site) : ReadSpec counter c.view
```

The receiver is a by-value pointer. The body proof dereferences it,
selects the actual member and either performs a checked prefix increment
or loads the integer. Increment requires both `Fits n` and `Fits (n+1)`.
Reading requires `Fits n` and preserves the predicate. The method exits
leave one expired receiver slot each. `Object.Runtime` excludes constant
evaluation and `Object.Ordinary` requires that the continuation leaves
dispatch phase unchanged. The proof covers ordinary calls outside
constructor and destructor dispatch. These rules do not treat arrays,
derived classes, replacement construction or dynamic allocation.

## Linking and cleanup

[CounterLink](../Theseus/Logic/CounterLink.lean) specializes the client
to the concrete implementation. `advance_framed` has the following type
with `Object`, `Iris` and `Iris.BI` open.

```lean
theorem advance_framed (c : Site) (n : Int) (lo : Fits n) (hi : Fits (n+2))
    (γ : GName) (R : Assertion) (i : Info) (k : Code) (vs : Stack) (sc : List Scope)
    (quiet : Ordinary k) (runtime : Runtime sc) (room : c.view.slots + 3 ≤ 2^31) :
    Call γ counter i advance [0] (.loc c.view.loc :: vs) (c.mem n 0 sc)
      iprop(CounterRep γ c n ∗ R) k vs
      (fun e out w => iprop(c.view.post γ (n+2) 3 sc (.num (n+2)) e out w ∗ R))
```

The postcondition permits just the returned integer, the updated view
with three expired slots, the predicate at `n+2`, the unchanged frame
and an empty observation word. The allocation bound counts the three
receivers, since the reference parameter itself allocates no block.

[CounterMain](../Theseus/Logic/CounterMain.lean) constructs `c` at 38
and `other` at 2. The client checks the two literal values against the
translated constructors. It uses `cpp_object_call` to apply
`Object.invoke_ref` with `CounterRep γ (other 38) 2` as the frame.
Here `other 38` identifies the second location in the store where the
first counter started at 38. After the call, the postcondition gives
ownership of `c` at 40 and the original frame.

[The source and storage checks](../Theseus/Logic/CounterLayout.lean)
keep the constructor arguments `n` and `m`, the call result `z` and the
final integer `r` symbolic through allocation and cleanup.
[The composition rules](../Theseus/Logic/CounterMainRules.lean) prove
`Main.values_after_call γ n m z` for the two field loads at the call
boundary. The load results are `z` and `m`. The caller initializes `y` with
`z` and uses the second receiver in the updated store, `readSite n m z`.
`Object.add_method` checks both operand orders of `y + other.read()`,
including the load of `y` on either side of the method call. The client
must establish `Fits (z+m)`. Scope exit consumes the three exclusive
permissions in order `y`, `other`, then `c`. Both object headers and both
field blocks have expired by the end of cleanup.

The linked result is `counter_verified : VerifiedMain counter (· = 42)
(fun _ => False)`. Adequacy excludes faults, termination reasons and
other normal results on every finite prefix. The separate
`counter_witness` supplies existence. [Results](../Theseus/Logic/Results.lean)
combines them in `counter_exact (o : Outcome) : OutcomeOf counter o ↔
o = .normal 42`. This argument makes no universal termination claim.
