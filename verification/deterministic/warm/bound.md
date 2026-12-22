# Charging declaration and scope checks inside the parent

Count changes the hit branch. Reset changes the replacement sequence.
In each edited module the unaffected getter and both branches stay at
their previous declaration boundaries. The three arms share the
[ranking certificate](ranked.md) and the [binder laws](../pair/current.md).
Only the latter's definitions and general proofs are imported. The
instance for the edited program is constructed **inside** the parent
in the same measured interval as the receipt check. The selected source,
enclosing statement and cleanup proof consume that instance.

The direct arm elaborates the getter and both branches. Declaration
reuse reopens only the getter. Subproof reuse also reads the choices
and the local proof, retaining the miss or the null case. All three
rebuild the modified sibling.

## One observation

These are raw Lean heartbeats for all 16 or 17 commands after imports,
using the [same meter](whole.md). Reading and validation are included
in elaboration. Add search, elaboration and checking for the measured
total. Gaps are outside those intervals.

| Edit | Arm | Visits | Search | Read | Validation | Elaboration | Checking | Gaps |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| Count | Direct | 6 | 398,119 | 0 | 3,372,465 | 15,055,029 | 2,044,677 | 148,673 |
| Count | Declaration | 6 | 398,119 | 10,086 | 3,374,863 | 15,008,362 | 2,044,792 | 140,028 |
| Count | Subproof | 0 | 0 | 41,703 | 4,212,169 | 14,683,936 | 2,051,547 | 93,308 |
| Reset | Direct | 2 | 932,324 | 0 | 2,537,653 | 9,594,773 | 1,890,034 | 212,803 |
| Reset | Declaration | 2 | 932,324 | 11,774 | 2,540,275 | 9,545,322 | 1,890,146 | 203,273 |
| Reset | Subproof | 0 | 0 | 142,891 | 2,950,137 | 8,855,868 | 1,839,431 | 113,223 |

With getter reuse fixed, Count saves 324,426 elaboration heartbeats
and Reset saves 689,454. The parent commands alone save 324,135 and
683,601. Count spends 6,755 more on checking. Reset saves 50,715 there.
Against direct elaboration the reductions are 371,093 and 738,905.
The comparison prices the changed source and proof together. Subtracting
the earlier observation would confound a change of proof structure with
the extra validation.

The [site inspection](../../../tests/framework/ranked/RankUse.lean.in)
uses the existing rank and binder auditors. It checks both projections of
the validation result, the exact stored lambda applied to the argument
and the shared evidence on the changed sibling. It rejects a beta
substitution and bypass of the binding at the same kernel type. The
rank checks separately reject reflexivity and an unused certificate.
The comparison matches all four parent and getter statements against
direct elaboration. Nineteen modules have named replay acknowledgements.

The three shared modules took 2.525 seconds to compile and 1.673 seconds
to replay. In table order by arm, the remaining job sums were 12.530,
17.345 and 21.300 seconds, including 3.371, 3.379 and 3.876 seconds
for replay. The audits differ. The extra ranked site inspection alone
took 3.551 seconds. Peak resident sizes in KiB were 1,680,880 for the
laws and 1,854,280, 1,891,556 and 1,904,516 for those arms.
During development the first generated Reset file used an unqualified
`suffix` and failed after 0.868 seconds. Its failed log was retained
separately. Qualifying `Bound.suffix` resolves the name. Only the
corrected files supply comparative counters. This observation uses
installed dependencies and an existing meter. It establishes neither
a paired median nor a reduction in elapsed time.

## Focused reproduction

Supply the [ranked inputs](ranked.md) and the directory containing just
`ModuleCost.lean` and its object from the [whole-file comparison](whole.md).
Use a new external absolute `out` and keep the logs and inputs in place.
The reader reconstructs expected source bytes and commands, checks the
27 process records, and enforces the production order before comparison.
The mutation command rejects 24 altered counters and four changes to the
order, inventory or audit. Neither reader runs proof commands.

~~~sh
set -eu
here=verification/deterministic/warm
python3 -IB "$here/bound.py" run "$ranked" "$meter" "$out" > "$out.json"
python3 -IB "$here/bound.py" check "$ranked" "$meter" "$out" --against "$out.json" > "$out.checked"
cmp "$out.json" "$out.checked"
python3 -IB "$here/test_bound.py" "$ranked" "$meter" "$out"
~~~
