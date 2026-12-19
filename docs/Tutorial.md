# Verify a debit and its callers from an empty directory

A voucher costs four units. The [header](../examples/tutorial/redeem.hpp)
debits the caller's credit, floors the result at zero and returns the new
balance. [One caller](../examples/tutorial/single/receipt.cpp) adds the
updated balance to its receipt. [Another](../examples/tutorial/repeated/checkout.cpp)
redeems twice, crosses the low-credit boundary and reads an unrelated local.
The header also supplies a small `restock` loop for practicing invariant repair.

This self-authored tutorial is a development example. Its commands require
Bash, the usual Linux command-line tools, Clang and a built Theseus checkout.
You can run the project outside that checkout without Python, a Lake file or
an editor plugin.

## Set up the tools

Start in the checkout containing [the example files](../examples/tutorial).
These commands use that checkout for the tools too. To reproduce the frozen
engine, keep `kit` pointing to these files and set `repo` to a separate
checkout of `f28396aeb1c895bfad7c184855c31957fbcb4cab` before building.
The tutorial files were added after that revision.

```bash
kit="$PWD/examples/tutorial"
repo="$PWD"
export CLANGXX=clang++-22 LEAN_NUM_THREADS=1
(cd "$repo" && lake build theseus Theseus.Framework Theseus.Framework.VCMode \
    Theseus.Library.Execution Theseus.Logic)
verify="$repo/scripts/theseus-verify"
```

Use Linux x86-64, Clang 22.1.2, Lean 4.37.1 from `lean-toolchain` and
the checked-in `lake-manifest.json`, including Iris-Lean at
`2875e0dfa76ed81e71d0df8cdd04973b96c711b1`. The
[protocol](FrameworkProtocol.md#starting-point) lists all pins. Use paths
without spaces or Makefile escapes. To run the walkthrough unattended,
use `bash "$kit/check.sh" "$repo"`. It makes and removes its own project.
The following manual steps keep your work for inspection.

## Import the header and one caller

```bash
project=$(mktemp -d)
cd "$project"
cp "$kit/redeem.hpp" "$kit/single/receipt.cpp" .
"$verify" import redeem.hpp receipt.cpp
```

The importer writes `AppLibrary.lean` and `AppProgram.lean`. Inspect the
flags, digests and declarations. The library defines `App.library`.
The linked program defines `App.program`. Both contain the actual translated
functions. The second includes `main`. To see the freshness check fail,
change one dependency without refreshing its translation.

```bash
cp "$kit"/{Contract.lean,Body.lean} "$kit/single/"{Client.lean,Witness.lean} .
cp AppLibrary.lean saved
printf '\n// revised\n' >>redeem.hpp
rc=0
"$verify" check redeem.hpp receipt.cpp 20 >stale.log 2>&1 || rc=$?
test "$rc" -eq 1
grep -F 'Missing or stale translation' stale.log
cmp saved AppLibrary.lean
cp "$kit/redeem.hpp" .
```

This restores the original bytes. For an intentional source change, run
`import` again, review both translations and recheck the proofs.

### What you must supply

For `check`, define `App.Spec` in `Contract.lean` and prove
`App.implementation` in `Body.lean`. In separate files prove
`App.caller` for every execution under the public specification and
`App.witness` for one actual execution with the stated result. The verifier
generates the link. It checks each of those four declarations.

For the additional `restock` proof, the loop rule requires a validity
invariant, a description of locals and array contents, a slot budget and
a decreasing rank. You choose their definitions. The named arithmetic
lemmas, `cpp_report` and `cpp_replay` are suggested ways to discharge or
inspect the resulting obligations. The final custom frame is optional.

## Specify the mathematical operation

[Contract.lean](../examples/tutorial/Contract.lean) has no generated imports.
The operation takes any signed 32-bit value, including a negative balance.

```lean
def remaining (n : Int) : Int := if n < 4 then 0 else n - 4

def Spec (p : Program) : Prop :=
  ∀ n : Int, Fits n →
    cpp_ref p "redeem" [n ↦ remaining n] returns remaining n
```

The arrow describes the update at the original live integer. The result
after `returns` describes the value of the call. The [reference contract](../Theseus/Logic/RefSpec.lean)
requires canonical storage and permission for that integer. It returns the
permission at the same lifetime generation and specifies the resulting
store, normal return and empty event word. The caller may frame separate
resources across the call.

In [Body.lean](../examples/tutorial/Body.lean) prove the law once for any
program linked to this header.

```lean
theorem implementation {p : Program} (link : Header.Linked library p) : Spec p := by
  intro n fit
  unfold remaining
  cpp_verify using link
```

The rule selects `int redeem(int&)` in the translated header and transports
the lookup through `link`. It checks both branch continuations. Only the
branch with `n ≥ 4` performs signed subtraction, so `Fits n` suffices even
at the minimum signed input.

## Diagnose a loop bound and repair it

The second function proof in `Body.lean` verifies `restock` independently for
arbitrary linked programs. Neither caller needs this theorem. It assumes a
valid caller-owned slice, a length representable as a nonnegative int,
side-effect-free argument evaluations as specified by
[Buffer.Contract](../Theseus/Framework/RangeCall.lean), and room for two
parameter slots. After return both slots are retired and the logical
slice consists entirely of fours.

The declaration key `_Z7restockPii` comes from `AppLibrary.lean`.
`cpp_select%` checks that definition, and `target.link link` carries the
lookup into an arbitrary linked program. The proof uses the public
`Buffer.implement` rule directly. Its key checks reduce even while
`link` remains a parameter. The second selection, at position zero,
checks the complete loop at the start of the imported function.

With `k` bins still pending, the prefix of length `k` is unchanged. The
remaining suffix is full. The loop reduces `k` by one before writing.
Try tracking only signed representability and stop at the write.

```bash
sed -e 's/valid k := k ≤ xs.length/valid k := k ≤ 2147483647/' \
    -e 's/rw \[size\]; omega/rw [size]; simp; try omega/' \
    -e '/    cpp_vc_next k/,$d' "$kit/Body.lean" >Body.lean
printf '    cpp_report\n\nend App.Restock\n' >>Body.lean
rc=0
"$verify" report --unit Body redeem.hpp receipt.cpp >bound.jsonl || rc=$?
test "$rc" -eq 2
grep -F 'index.pure.bound' bound.jsonl
```

Read the arithmetic goal at `redeem.hpp:15:5`. With `k + 1` bins pending
you have `k + 1 ≤ 2147483647`, but writing index `k` needs `k < xs.length`.
The unfinished preservation and exit obligations are visible too. Strengthen
`valid k` to `k ≤ xs.length`. At entry `k` equals the length. In the active
branch `k + 1 ≤ xs.length` now yields the required strict bound. The repaired
proof uses these steps.

```lean
    cpp_replay "index.pure.bound" => rw [size]; omega
    cpp_vc_next k
    cpp_vc_auto
    cpp_replay "next.footprint" => exact advance xs k bound
```

`size` proves the logical slice keeps its original length. `advance` proves
the list update moves the boundary by exactly one. These are local
mathematical lemmas. `cpp_vc_next` also requires a **strict** decrease in
the natural rank. At rank zero the filled suffix is the entire slice.
Restore the complete theorem and inspect it independently.

```bash
cp "$kit/Body.lean" .
"$verify" interactive Body redeem.hpp receipt.cpp
```

## Correct a caller and close the result

[Client.lean](../examples/tutorial/single/Client.lean) imports the contract
and translated program. Its only operation premise is `Spec program`.
A common mistake is to add the **old** balance 14 to the receipt 10.
Try that claim while keeping the C++ and contract fixed.

```bash
sed -e 's/ = 20/ = 24/' -e '/cpp_client/a\  cpp_report' \
    "$kit/single/Client.lean" >Client.lean
rc=0
"$verify" report --unit Client redeem.hpp receipt.cpp >answer.jsonl || rc=$?
test "$rc" -eq 2
cat answer.jsonl
```

The single remaining equality is `Int.ofNat 20 = Int.ofNat 24` at
`receipt.cpp:6:10`. The reference update changed the balance to 10.
Restore the correct open theorem and run the full pipeline.

```lean
theorem caller (spec : Spec program) : VerifiedMain program (· = 20) (fun _ => False) := by
  cpp_client
```

```bash
cp "$kit/single/Client.lean" .
"$verify" check redeem.hpp receipt.cpp 20
```

The [link](../scripts/VerifyLink.lean.in) proves the actual `Header.Linked`
certificate, applies the provider and closes the caller. Adequacy yields
`NormalResult` for **every** reachable finite prefix under all modeled
choices. Every live prefix has a next step. Every final result is normal 20.
[Witness.lean](../examples/tutorial/single/Witness.lean) independently uses
`Library.Execution.witness 220 (by decide +kernel)` to show one execution
really reaches 20. The fuel applies only to this witness. The
[audit](../scripts/VerifyAudit.lean.in) checks the outcome equivalence,
imports, proof dependencies and permitted axioms. The command replays all
eight units and checks freshness again. This establishes safety and exact
reachable outcomes. Termination of every possible execution would require
a further argument.

## Reuse the provider and extend the frame

```bash
cp "$kit/repeated/"{checkout.cpp,Client.lean,Witness.lean} .
"$verify" import redeem.hpp checkout.cpp
"$verify" check redeem.hpp checkout.cpp 14
```

The second caller starts at 7, observes 3 and then 0. The unrelated marker
11 survives both calls. The ordinary `cpp_client` proof needs no new rules.

Now add a user predicate to the same program. [Custom.lean](../examples/tutorial/repeated/Custom.lean)
defines `OddMarker γ a g n` as ownership of the marker at its original address
and generation together with the fact `n % 2 = 1`. The lemma `markerView`
proves both directions of `Source.Represents` for odd values. Packaging
requires the oddness proof. Unpacking recovers the exact permission.

```lean
  cpp_main
  cpp_local marker
  cpp_local credit
  cpp_use (spec 7 (by cpp_range)) framing marker as (markerView 11 (by decide))
  cpp_client_run
```

This is an assisted variation. The first call uses the public framing
interface explicitly. The resumed proof automatically handles the next
call and return. Keep the same C++, contract, provider and witness.

```bash
cp "$kit/repeated/Custom.lean" Client.lean
"$verify" check redeem.hpp checkout.cpp 14
```

See the [external command reference](Verify.md) for the exact file
interface and [verification conditions](Conditions.md) for more replay
and invariant examples.
