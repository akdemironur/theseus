# Audit a contract against examples and counterexamples

Run `theseus audit --target NAME --json` from a locked project. The command performs fresh verification, adds a checked assessment module and runs independent kernel replay. The answer has schema `theseus.project/v1` and status `audited` when those checks complete. **Read the separate domain judgment.** A logically valid theorem can have contradictory hypotheses.

## Supply ordinary Lean evidence

Use a named precondition `App.allowed` in the definitions of `App.Claim`. Prove exactly one of the following statements in a module imported by `Proof`, or in `Proof.lean` itself.

* `App.nonempty : App.allowed [2,1] 0` gives an explicit domain point. Adapt the arguments to the predicate. The type must be an application of the named predicate, with no extra premises.
* `App.noInputs : ∀ xs key, ¬ App.allowed xs key` proves that the entire named predicate excludes every input. Quantify all arguments in order. An excluded point or a contradictory user-supplied extra restriction cannot serve as this theorem.

With neither declaration the result is `unknown`. A malformed declaration or an unattached `App.allowed` is refused. The checker traces types, definitions and constructors from the claim to the named predicate. This link is syntactic. Inspect the actual theorem to confirm which input restriction the predicate represents. A sample for a list domain alone says nothing about realizability of memory, aliasing, ownership, other guards or native executions. Give separate witnesses where needed.

Any direct theorem in `App.Audit` appears as an observation, including its exact statement and axioms. `unused_by_this_term` lists proof arguments of leading explicit lambdas that occur in neither the remaining binders nor the elaborated body. This is evidence about one proof term. It can miss unused premises behind a definition, implicit parameter, tactic-generated recursor or wrapper. Prove a separate equivalence or implication to establish redundancy. `direct` lists syntactic constants from the proof, while the ordinary acceptance audit still follows transitive dependencies. User-chosen theorem names have no special truth status.

## A sorted mutant that loses data

The [disposable project](../examples/terminal/audit/) replaces the Dutch flag operation by a loop that writes only zeroes. It keeps the signature, six private slots, allowed colors, write region and ownership assumptions. Its deliberately weak contract requires a sorted result. Start from an installed SDK in Bash.

```sh
sdk=$(cd "$(dirname "$(command -v theseus)")/.." && pwd -P)
src="$sdk/examples/terminal/audit"
work=$(mktemp -d)
cd "$work"
cp "$src"/{CMakeLists.txt,flag.cpp} .
cmake -S . -B build -G Ninja -DCMAKE_CXX_COMPILER=clang++-22
cmake --build build
theseus init
theseus inspect --function 'dutch_flag(int*, int)' --target mut
theseus generate
cp "$src"/{Spec.lean,Proof.lean} verification/mut/
theseus lock
theseus audit --json
```

The checked call proof covers all lengths from zero through signed INT_MAX with allocated slices, permitted values, sufficient room and memory-preserving argument evaluations. It proves that the mutant **survives** this weak specification. The judgment includes the following fields, shown in part.

```json
{
  "status": "audited",
  "assessment": {
    "format": "theseus.assessment/v1",
    "domain": {
      "status": "witnessed",
      "evidence": {"name": "App.nonempty", "statement": "App.allowed [2, 1] 0"}
    }
  }
}
```

Look up the three `assessment.observations` by name. `App.Audit.bounded` ignores its color hypothesis while proving a length fact. `App.Audit.redundancy` proves a specific arithmetic equivalence. `App.Audit.loss` proves that [0,0] is sorted but fails the permutation requirement on [2,1]. The optional [development test](../tests/terminal/audit.py) separately compiles and runs that defined example and checks both native output cells. A native sample cannot exclude other behaviors. The [full partition proof](Tasks.md) establishes sorting and permutation together over the real three-way implementation.

Strengthen this disposable contract and inspect the change before explicitly adopting the proposed revision.

```sh
sed -i 's/fun _ _ a v => v = .unit/fun xs _ a v => v = .unit ∧ a.Perm xs/' verification/mut/Spec.lean
theseus verify --json
theseus lock --revision
theseus audit --json
```

First expect `stale` under the original lock. The revised proof leaves an open loop-exit goal at `flag.cpp:7:12`, reduced to `List.replicate xs.length 0 = xs`. That residual alone only says the proof failed. The checked list countermodel explains exactly why the stronger clause matters. The earlier lock remains in the project's history. Restore the original weak demonstration with `cp "$src/Spec.lean" verification/mut/; theseus lock --revision`.

## Contradictory and unrelated controls

In a fresh copy of the weak example, change `App.allowed` to add `False ∧` immediately before `Mutable.Elements`. Replace the nonempty theorem by

```lean
theorem noInputs : ∀ xs key, ¬ allowed xs key := fun _ _ h => h.2.1
```

After `theseus lock --revision`, run `theseus audit --json`. The theorem is still provable. The domain status is `contradictory`. In a separate control, keeping the weak contract and replacing the witness by `theorem nonempty : True := trivial` leads to `rejected`, since a proof of True gives no domain sample. The deterministic regression runs these steps with `python3 tests/terminal/audit.py "$sdk"` from a development checkout. The product commands and the checked evidence use Lean only.

For a checked distinction between an insufficient postcondition, an abstract bad loop exit and an implementation counterexample, see [concrete playback](Playback.md). Classification of mutations depends on the scope of each proof or observation. Treat compilation failures, stale files, unresolved obligations and exhausted budgets separately.
