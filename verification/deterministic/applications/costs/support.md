# Support files added or changed in the eleven application scopes

The [reviewed intervals](support.json) assign **183,885 handwritten Lean
tokens** that previously had no primary category. They cover every new or
changed file among the 880 files with unassigned lines in the
[resolved application graph](closure.md). Their 87 files are disjoint
from the [earlier assignments](categories.md). Every one was wholly
unclassified. Import membership alone cannot say which declarations a proof
used, whether a rule was reusable or what a new user would have to write.

| File comparison at the same path | Files | Lines | Handwritten tokens | Mechanical | Authored |
|---|---:|---:|---:|---:|---:|
| Absent in the launch tree | 81 | 13,644 | 169,951 | 106,741 | 161,726 |
| Different bytes | 6 | 910 | 13,934 | 10,097 | 13,068 |
| Newly classified | 87 | 14,554 | 183,885 | 116,838 | 174,794 |
| Identical bytes, remaining unassigned lines | 793 | 66,709 | 804,618 | Open | Open |

This comparison charges the **whole** current file on a change. It includes
retained lines and relocated proof work. The 793-file remainder contains
the [127,795 historic shared tokens](historic.md), now priced in a separate ledger. The comparison
uses exact path and content, without inferring authorship or detecting
renames.

## Review and scope

The [ledger](support.json) uses inclusive ends. For example `14:s 18:a`
assigns setup through line 14 and adapter from 15 through 18.
The [reader](support.py) requires the original category report to match
the current graph, validates every selected source hash and refuses overlap
or gaps. Tags give a primary file role and secondary context. They describe
the code, with no discount for common infrastructure.

| Code | Classification | Lines | Tokens |
|---|---|---:|---:|
| `c` | Specification | 2,118 | 36,474 |
| `m` | Model | 383 | 3,630 |
| `r` | Representation | 578 | 7,222 |
| `i` | Invariant and ghost input | 291 | 3,577 |
| `d` | Domain facts | 602 | 7,053 |
| `p` | Proof | 6,911 | 93,407 |
| `a` | Adapter | 1,934 | 23,142 |
| `h` | Hint | 43 | 289 |
| `s` | Setup | 1,408 | 7,367 |
| `z` | Audit | 286 | 1,724 |

Mechanical counts proof, adapter and hint. Authored adds the five input
categories. The [statement convention](other_spans.md#review-conventions)
keeps internal helper signatures with their implementations. Independent
arithmetic and event equations are domain facts. Preservation of execution,
memory and ownership counts as proof. Rule selection, source construction,
binding and tactic implementation count as mechanical work. The example
[transfer source](../../../../tests/framework/clients/OwnerTransfer.lean)
includes handwritten expressions and positions. The
[reset binding](../../../../tests/framework/edits/Reset.lean) checks
concrete paths and indices. Neither contribution disappears when a caller
uses a short command.

## Overlapping application scopes

The first three cost columns below include only this supplement. The last
two charge each whole file to the first task that reaches it, once in the
listed order and once in reverse. Zero means an earlier task already paid.
For instance the five invocation jobs share large parts of the combined
and ownership modules. The reverse job also reaches queue and unique
refinement examples through the views import.

| Application | All tokens | Mechanical | Authored | Forward | Backward |
|---|---:|---:|---:|---:|---:|
| award | 84,753 | 63,502 | 81,110 | 84,753 | 0 |
| erase | 110,353 | 78,066 | 105,915 | 25,600 | 23,555 |
| reverse | 21,475 | 10,583 | 20,484 | 19,430 | 21,475 |
| queue | 86,534 | 64,287 | 82,837 | 1,781 | 0 |
| growth | 27,861 | 17,598 | 26,591 | 27,457 | 18,196 |
| unique | 84,753 | 63,502 | 81,110 | 0 | 0 |
| tree | 5,363 | 1,733 | 5,192 | 4,005 | 4,005 |
| failed-body | 12,638 | 7,616 | 12,307 | 2,973 | 12,234 |
| search | 5,620 | 3,578 | 5,197 | 4,262 | 4,262 |
| fifo | 16,630 | 7,095 | 14,630 | 13,624 | 15,405 |
| combined | 84,753 | 63,502 | 81,110 | 0 | 84,753 |
| Union | 183,885 | 116,838 | 174,794 | 183,885 | 183,885 |

Simply adding the eleven scopes would yield 540,733 tokens. The supplement
plus `assignedAndExtension` yields 328,274 handwritten tokens in 26,854
lines, including 202,792 mechanical and 294,843 authored tokens.
The 804,618 unassigned tokens, 277,979 declaration-only tokens, 1,490
traversal-only tokens and 4,744 disputed tokens complete the 1,417,105
unmarked Lean total. The generated material and other languages remain
in the [whole source report](closure.md). This is a source sensitivity
study. Matched cost improvements and complete attribution remain open.

## Check the review

Use `out` and `d` from the [category commands](categories.md#check-the-partition).
The optional history check uses the reader in the
[checkout instructions](../README.md#reproduce-the-source-inventory)
to read the fixed Git tree. Omit the flag on both commands in a source export without the
original objects. That mode relies on the pinned original hash map and
sets `historyChecked` to false.

~~~sh
python3 -IB -W error "$d/support.py" "$out/closure.json" "$out/categories.json" \
  --check-history > "$out/support.json"
python3 -IB -W error "$d/test_support.py" "$out/closure.json" "$out/categories.json" \
  "$out/support.json" --check-history
~~~

[The second calculation](test_support.py) reads the ledger independently
of its expander. It checks 1,536 intervals, full-file charges, individual
tasks, first consumers in both orders and the remaining unclassified lines.
It shares the lexical meter, graph and historical blob reader. It rejects
a substituted source, an omitted file, invalid ranges and altered totals.
For the category report starting with `0d3823d3`, the report with history
checking has SHA256
`6ebe5d50f19ce575fef57cf2e5c594b089bfc0172d35fa0f63ab2979e2a8ac73`.
The earlier report with history checking had SHA256
`136ffa7cda71a4681c512ab0e661be92a9fc4637f6d7bcbf3ff5413398d10982`.
