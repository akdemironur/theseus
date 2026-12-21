# Independent derivations of the same three loop rules

[SeparateLoop](../../Theseus/Framework/SeparateLoop.lean) implements two
passes over the local effects used by the [joint constructor](joint.md).
The `Costs` pass computes a structural budget from the two decisions. It
proves equality to the public recurrence and the balance and final slot
equations. Its execution uses `While.account` with the operational
projection of the laws. The `Resources` pass uses runtime and primitive
representation changes. It proves restoration and composes the changes
on every admissible path. The path is an input to that theorem. The
resource pass needs no computed terminal payment.

`combine` instantiates both results on one execution. At that point the
common adapter can project an indexed rule or the physical traversal.
The joint proof instead threads a prefix of released identities and the
indexed update through the same execution invariant as the charge.

## Focused check

After the [joint commands](../../tests/framework/partial/README.md) with
the same shell and object directory, use the following commands.

```sh
f=Theseus/Framework/SeparateLoop
lake env lean -j1 -o ".lake/build/lib/lean/$f.olean" "$f.lean"
for f in tests/framework/KernelDeps tests/framework/partial/Separate
do
  lake env lean -j1 -o "$objects/$f.olean" "$f.lean"
done
lake env leanchecker -v tests.framework.KernelDeps \
  Theseus.Framework.SeparateLoop tests.framework.partial.Separate
```

[Separate](../../tests/framework/partial/Separate.lean) applies both
automatic routes, then replaces exactly the numeric pass and exactly
the resource pass by hand in each application. All four routes expose
the same open target for each case. The coupled case additionally
checks concrete paths with totals 6, 8 and 2. At the rank-one stop the
independent resource pass succeeds and the numeric proof rules out
a second terminal slot.

The six dependency checks walk proof terms, types and inductive
constructors. They require the intended pass, exclude the disabled
pass and reject use of the joint inference lemmas in the independent
arms. These checks cover local theorem dependencies. Matched user
input, elaboration and replay costs, full audits and the remaining
direct comparison arms are still to be measured.
