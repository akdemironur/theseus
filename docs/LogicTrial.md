# Independent applications of the public interface

## Dial rotation

The [tutorial](LogicTutorial.md) introduces the proof rules used here.
See the [archived interface](LogicVersion-2a97447.sha256) and the
[current source manifest](LogicVersion.sha256) for the two versions.

The [C++ program](../Theseus/Trial/Dial/dial.cpp) advances a 12-hour
dial by five positions. A call on 10 wraps to 3. A second call on
the same cell advances to 8. Both calls frame a marker at 4, and the
caller adds the two readings to the unchanged marker.

The [client](../Theseus/Trial/Dial/Client.lean) imports `Theseus.Logic`
and [its translation](../Theseus/Trial/Dial/Program.lean) alone. It
declares the caller before proving the implementation. The types in
namespace `Theseus.Trial.Dial` are

```lean
def advance (n : Int) : Int := if n < 8 then n + 5 else n - 7

def Spec (p : Program) : Prop :=
  ∀ n : Int, 1 ≤ n → n ≤ 12 →
    cpp_ref p "rotate" [n ↦ advance n] returns advance n

theorem caller (spec : Spec program) :
    VerifiedMain program (· = 15) (fun _ => False)
theorem implementation : Spec program
theorem verified : VerifiedMain program (· = 15) (fun _ => False)
theorem only {o : Outcome} (path : OutcomeOf program o) : o = .normal 15
theorem witness : OutcomeOf program (.normal 15)
theorem exact_result (o : Outcome) : OutcomeOf program o ↔ o = .normal 15
```

`MarkerRep` owns a cell and proves its value lies on the dial. The
first `cpp_use` packages this predicate. The second consumes the
referent returned at 3 and carries the same predicate. The final
marker load uses `Source.Reads.kept`. Both branches of `rotate` are
proved for all inputs satisfying the contract. The caller proof
depends on the specification, and linking discharges it.

The [execution witness](../Theseus/Trial/Dial/Witness.lean) uses
`initial_sound` with 250 steps. Direct `rfl` exceeded three million
elaboration heartbeats for this term. The witness projects normal
outcomes to `Option Int`, checks the projected equality with
`decide +kernel` and proves that success implies the required outcome
by cases. Every other outcome projects to `none`. This avoids a global
equality instance and leaves the universal proof independent of fuel.

```sh
lake build theseus Theseus.Logic
.lake/build/bin/theseus import Theseus/Trial/Dial/dial.cpp Theseus/Trial/Dial/Program.lean --name Theseus.Trial.Dial.program
lake build Theseus.Trial.Dial.Program
sed '/^theorem implementation/,$d' Theseus/Trial/Dial/Client.lean | lake env lean --stdin
lake build Theseus.Trial.Dial.Client Theseus.Trial.Dial.Witness
printf '%s\n' 'import Theseus.Trial.Dial.Witness' 'open Theseus.Trial.Dial' \
  '#check verified' '#check witness' '#print axioms exact_result' | lake env lean --stdin
```

## Metered bill

This [earlier trial](../Theseus/Trial/Tariff/meter.cpp) used the
[previous interface snapshot](LogicVersion-Tariff.sha256). Its
[proof](../Theseus/Trial/Tariff/Client.lean) remains a regression.

The first ten units cost five each and later units cost three. The
specification charges three for every unit and two more for each of
the first ten. The implementation branches and computes the two prices
separately. The cell receives the usage subtotal. The returned integer
also includes a fixed fee of seven.

In `Theseus.Trial.Tariff` the contract and linked result are

```lean
def subtotal (units : Int) : Int := 3 * units + 2 * min units 10

def Spec : Prop :=
  ∀ units : Int, 0 ≤ units → Fits units → Fits (subtotal units + 7) →
    cpp_ref program "bill" [units ↦ subtotal units] returns subtotal units + 7

theorem implementation : Spec
theorem caller (spec : Spec) : VerifiedMain program (· = 72) (fun _ => False)
theorem verified : VerifiedMain program (· = 72) (fun _ => False)
theorem only {o : Outcome} (path : OutcomeOf program o) : o = .normal 72
theorem witness : OutcomeOf program (.normal 72)
theorem exact_result (o : Outcome) : OutcomeOf program o ↔ o = .normal 72
```

`cpp_if` supplies the two facts needed to simplify `min`. The store and
return rules expose the intermediate multiplication and addition bounds.
The caller owns a second live integer with predicate
`Credit γ a g n = iprop(⌜0 ≤ n ∧ n ≤ 20⌝ ∗ point γ a g n)`.
`credit_rep` packs and opens this predicate using Iris proof mode.
`cpp_use` checks that the two cells are disjoint and frames the credit
across the call. Its continuation has both the returned permission and
the exact changed store. The closed return expression uses the actual
loads in this store. At usage 18 the subtotal is 74, the bill is 81
and subtracting the unchanged credit of 9 leaves 72.

`adequacy verified s path` covers every finite prefix. The
[separate witness](../Theseus/Trial/Tariff/Witness.lean) uses
`initial_sound` for the converse of the exact result. A fuel limit
appears only in that existence proof.

## Recheck the metered bill

Run from the repository root. For a new translation run
`theseus import` with `--write` added. The checked-in one needs only
the comparison below.

```sh
lake build theseus Theseus.Logic
.lake/build/bin/theseus import Theseus/Trial/Tariff/meter.cpp Theseus/Trial/Tariff/Program.lean --name Theseus.Trial.Tariff.program
lake build Theseus.Trial.Tariff.Program
lake env lean Theseus/Trial/Tariff/Client.lean
lake build Theseus.Trial.Tariff.Witness
printf '%s\n' 'import Theseus.Trial.Tariff.Witness' 'open Theseus.Trial.Tariff' \
  '#check verified' '#check witness' '#print axioms exact_result' | lake env lean --stdin
```

For a separate developer check of the public module, tutorial, all three trials
and their dependencies, run `lake build` once to obtain the packages
and then `python3 scripts/logic_tutorial.py --clean`. The
[reproduction script](../scripts/logic_tutorial.py) copies the package
source checkouts into a temporary project, omits all build directories
and passes `--no-cache` to Lake.

## Temperature charge

[The first application](../Theseus/Trial/penalty.cpp) measures the
distance of a temperature reading from 20. It stores the distance and
returns three times that amount. The [proof](../Theseus/Trial/Client.lean)
checks both subtractions for arbitrary representable inputs with a
representable charge. `distance` proves the equation with
`(n - 20).natAbs`. The caller frames a nonnegative base fee of 6.
At 13 degrees the charge is 21 and the result is 27.

The [witness](../Theseus/Trial/Witness.lean) proves this closed run by
reflexivity using the same rule as the [tutorial](LogicTutorial.md).
