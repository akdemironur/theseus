# Proving calls that update an integer array

[The source](flag.cpp) is an ordinary three-way partition. The caller
supplies a live array containing only 0, 1 and 2. The function sorts it
in place. Sorting alone would allow a broken implementation which fills
every cell with zero. `Perm` also preserves multiplicities.

[Flag.lean](Flag.lean) contains this complete declaration.

```lean
cpp_mutable program "_Z10dutch_flagPii"
  requires (fun xs _ => xs.length ≤ 2147483647 ∧ Elements xs (fun v => 0 ≤ v ∧ v ≤ 2))
  modifies allCells
  ensures (fun xs _ a v => v = .unit ∧ a.Perm xs ∧ a.Pairwise (· ≤ ·))
  invariant (fun xs _ a lo mid hi _ =>
    a.Perm xs ∧ lo ≤ mid ∧ mid ≤ hi ∧ hi ≤ a.length ∧
    Each a (fun i v => (i < lo → v = 0) ∧
      (lo ≤ i → i < mid → v = 1) ∧ (hi ≤ i → v = 2)))
  decreases (fun _ _ _ _ mid hi _ => hi - mid)
```

Binders in `requires` are the original array and the optional integer
argument. Its length is `xs.length`. The current array and result follow in
`ensures`. In the invariant and measure the original array, optional argument
and current array are followed by locals **in declaration order**. The last
underscore here ignores the temporary. Its writes, reads and value are still
checked. The caller chooses the invariant and measure in this mode.

## What Lean verifies

All six commands import the same [engine](../../../Theseus/Framework/MutableInfer.lean)
and their own imported translation. None imports a sibling proof. The engine
derives the argument layout, private block count and order, loop state,
resolved reads and updates and every branch successor. Array reads use
the version at their evaluation point. For example, a saved cell used
after the first store still denotes the original value. An ordinary new
read sees the intervening store, including on aliasing paths.

| Declaration and source | Guaranteed result | Slots |
|---|---|---:|
| [Dutch flag](Flag.lean) · [C++](flag.cpp) | Sorted permutation, including repeated values | 6 |
| [Reverse](Reverse.lean) · [C++](transfer.cpp) | Exact reversal, including a middle cell swapped with itself | 5 |
| [Partition](Partition.lean) · [C++](transfer.cpp) | Permutation, returned boundary, values below the key on the left and at least the key on the right | 6 |
| [Remove](Remove.lean) · [C++](transfer.cpp) | Return length of the stable prefix excluding the key, preserve every cell at or beyond that length | 5 |
| [Fill and count](Fill.lean) · [C++](transfer.cpp) | Write each index, count values below the key using a read after the store | 5 |
| [Partial update](Frame.lean) · [C++](frame.cpp) | Write indices below a signed limit, preserve every other cell, length argument last | 4 |

For remove, the proof gives `w ≤ xs.length` and equality of `a.take w`
to the filtered list. The same-length result therefore fixes `w` exactly.
All six cover empty allocated ranges. [The call rule](../../../Theseus/Framework/MutableCall.lean)
requires read-only evaluation of every argument in the same memory,
indexed slice ownership with a live range, the stated input domain and
room for the listed slots up to the block limit of 2³¹. It quantifies
over modeled argument orders and caller continuations. It returns a
silent normal exit, a unit or representable signed result, the same
generation and length, restored scopes, retired private blocks and a
frame for unrelated resources. It requires an allocated range even
for length zero. The [read-only route](../scalar-auto/README.md)
also supports null with zero length.

[Flow analysis](../../../Theseus/Framework/MutableFlow.lean) walks the
imported syntax with a 128-step syntax budget and a limit of 256 paths.
The input has one integer pointer and one or two integer formals.
With two, the length must be uniquely visible in the guard or the
initializers of its operands. Use initialized integer locals, one
pre-test loop, pure comparisons, assignments, prefix increments or
decrements, nested branches, and void fallthrough or one final integer
return. Signed data flowing from cells or the extra parameter remain
signed. Index coordinates are natural numbers. Unsupported conversions,
arithmetic or ambiguous lengths can leave an obligation or stop analysis.
The user-supplied natural measure must be positive exactly while the
guard holds. Slot cost is independent of this measure.

[Array equations](../../../Theseus/Framework/MutableLaws.lean) and
[quantified reasoning](../../../Theseus/Framework/MutableVC.lean) handle
indexed writes, aliases, permutation, reversal and filtered prefixes.
`cell` makes specifications total. Every actual access needs an
in-bounds proof. The operational rules check signed intermediate
values. The proof must initialize the invariant, read the actual guard,
preserve the invariant and strictly decrease on each continuing path,
then derive the postcondition at exit. `modifies` limits each destination,
even for writes of unchanged values. Final outside-region equality
also appears in the public judgment. The proof scripts use checked
rewriting, arithmetic and `grind only`. No finite test establishes
these universal claims.

## Check the evidence

With the CLI and base Lean library built, run the focused recipe from
the repository root.

```sh
bash tests/framework/mutable/verify.sh
```

It prints the output directory, checks source and translation hashes,
builds the shared modules once, checks all imports against C++, verifies
the six separate providers and [their audit](AuditMutable.lean), and
checks the [downstream caller](Consumer.lean). The audit pins argument
orders, domains, results, slots, exact dependencies in the live loop,
the permission predicate of all eleven distinct checked write terms,
and the three standard axioms. It rejects direct store bypasses in
application modules. The five later modules each share two checked
equation declarations with Flag. These are `outside.eq_1` and
`allCells.eq_1`. The audit accounts for each occurrence.
[The projection rules](../../../Theseus/Framework/MutableBridge.lean)
recover the existing two-argument `Buffer.Contract`, including the
canonical sorted result. The caller can pass only a prefix and
recover an arbitrary suffix unchanged.

The last steps compare the 17 named replay acknowledgments and the
[eleven first diagnostics](controls.txt). The [mutations](controls.sh)
cover the return value, initialization, guard equivalence, read and write
bounds, a lost saved value, signed overflow, the filter condition,
an unauthorized self-assignment, stalled progress and a bad signature.
For example, replacing the saved value by a read of the overwritten
source loses the permutation proof. Check `edits/lost-store/diagnostic.txt`
in the output directory for the original context, branch and residual.

## Source cost

Each cell below gives physical lines and lexical tokens. The invariant
is part of the command, which is part of the file. No application has
a manual Lean proof body, helper lemma, hint, branch plan or slot table.

| Function | File | Command | Invariant | Emitted text |
|---|---:|---:|---:|---:|
| Dutch flag | 17 / 186 | 9 / 154 | 4 / 74 | 65 / 942 |
| Reverse | 18 / 166 | 10 / 130 | 5 / 75 | 37 / 509 |
| Partition | 17 / 192 | 9 / 156 | 3 / 59 | 51 / 646 |
| Remove | 19 / 203 | 11 / 167 | 4 / 65 | 51 / 562 |
| Fill | 16 / 149 | 8 / 113 | 2 / 41 | 51 / 599 |
| Partial update | 15 / 156 | 7 / 124 | 2 / 40 | 51 / 499 |
| Total | 102 / 1,052 | 54 / 844 | 20 / 354 | 306 / 3,757 |

The prior independent hand-written Dutch flag comparison has 211
lines and 2,154 tokens across its proof and zone definitions. It
supplies no proof inputs to this engine. At the decoder revision the five added framework
modules cost [924 lines and 10,777 tokens](../../../verification/deterministic/scalar-cost/total.md). Five reused scalar modules
cost 743 lines and 9,597 tokens. The additional projection library,
consumer including checks, and provider audit cost 93 / 1,217,
48 / 644 and 212 / 3,073 respectively. The three ordinary C++ files
have 105 lines and the imported Lean programs have 1,590 lines.
There is no demonstrated reduction in total project cost here.

[The source meter](../../../verification/deterministic/scalar-cost/mutable.py)
checks the source and trace inventories. The current inventory separates
the five mutable modules (770 lines, 8,950 tokens), five scalar modules
(740 lines, 9,415 tokens), `RangeCall` and `RangeMode` (343 lines, 3,828
tokens), and `LoopSyntax` (187 lines, 1,914 tokens). The last three groups
are shared with read-only inference. Count each shared file once when
comparing both engines together.
Use the printed output directory as `$out`.

```sh
python3 -IB verification/deterministic/scalar-cost/mutable.py "$out"
```

The emitted count covers layout, loop definition and theorem text in
`trace.Theseus.mutable.infer`. It excludes syntax quotations for the
selection, user terms and statement, compiled terms, the underlying
logic and tooling. It measures generated text separately from authorship.
