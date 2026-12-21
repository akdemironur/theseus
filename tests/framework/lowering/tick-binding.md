# Who owns the increment operand?

[TickBinding.agree](TickBinding.lean) derives agreement from any
[scalar loop certificate](../../../Theseus/Framework/LowerCheck.lean).
It ties the initializer, condition load and operand of `++i` to one
[dispatch read](../../../Theseus/Framework/Binding.lean) with a single
definition. All three [occurrences](../../../Theseus/Framework/Occurrence.lean)
carry the native key, signature and function position.

The native reader follows the selected initializer, cast, variable and
prefix increment in the imported tree. The typed reader checks the projected
reference against the initializer's owner, ID and raw child slots. Both
check the function position. The [audit](TickBindingAudit.lean) separates
the two reader implementations and their direct verdict proofs from each
other and from the joint proof.

| Function | Position | Binder | Native operand path | Original, native / typed | Swapped owner, native / typed | Wrong position, native / typed |
| --- | ---: | --- | --- | --- | --- | --- |
| `for_sum` | 0 | d2 | `[1,1,2,0,0]` | accept / accept | reject / reject | reject / reject |
| `for_find` | 1 | d5 | `[0,1,2,0,0]` | accept / accept | reject / reject | reject / reject |

`sumSwapped` and `findSwapped` assign the other function's owner to
the increment reference alone. The emitted function, algorithm schema
and both original condition reads stay identical. The new readers and
the existing full certificate reject this change. The position tests
exchange the supplied indices while keeping the actual functions fixed.
These are typed input controls over the original two imports. The
[trusted Clang projection and one-way simulation](README.md) are unchanged.

## Reproduce against retained objects

From the repository root set `lower` to the absolute output of the
original checked projection and `out` to a new absolute directory.
Use the same checkout, toolchain and retained dependencies.

```sh
set -eu
mkdir "$out"
d=tests/framework/lowering
mkdir -p "$out/$d"
for f in "$lower"/objects/tests/framework/*.olean "$lower"/objects/"$d"/*.olean
do
  ln -s "$f" "$out/${f#"$lower"/objects/}"
done
deps=$(python3 -IB -c 'import json,sys; print(json.load(open(sys.argv[1]))["lean_path"])' "$lower/check.json")
unset LEAN_SRC_PATH
export LEAN_PATH="$out:$deps" LEAN_NUM_THREADS=1
for m in TickBinding TickBindingAudit
do
  lean -j1 -R . -o "$out/$d/$m.olean" "$d/$m.lean"
done
leanchecker -v tests.framework.lowering.TickBinding tests.framework.lowering.TickBindingAudit
```

Expect eight assumption reports, one audit message and both replay
acknowledgements. The focused development check took 0.90 s per
compilation and 2.28 s for named replay against imports. The two
compiled modules occupied 697,400 and 2,728 bytes.
