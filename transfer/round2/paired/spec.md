# Conditional quote

This is a self-authored application selected after the second freeze.
It combines two public interfaces without access to their implementations.
A customer sees a promotional price until a deposit has been accepted.
An unfunded request keeps the promotion. With funding the application
removes the promotion and returns the latest base price, even if it was
revised under the promotion.

The fixed request starts at 42 with a promotion to 7. Funding of 14
succeeds. The revised base is 55. The rejected amendment of 9 leaves the
original funding in place, so the quote is 55. Provisional identity 1
expires before committed identity 0. The negative goal asks for 56.

Generated requests vary declaration order, funding history and the form
of the decision. A rejected first payment, no payment, an amendment that
succeeds and one that fails are legal. Both public laws must hold for
every legal input. The caller requires a single ordered pair of disjoint
operation tables, with no shared resources or aliases. Calls are sequenced.
Only initialized, bounded signed integers are submitted. Every return
closes both lifetimes in reverse declaration order, including early exits.
The external assumptions on allocation, native target and finite slots
in the component specifications still apply.
