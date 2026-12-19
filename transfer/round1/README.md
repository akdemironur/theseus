# First independent selection

These are self-authored examples. Their authors knew the development
examples and the [frozen public interface](../../docs/FrameworkFreeze.md).
All four designs were selected after commit `f28396a`. The first candidate
in each category was retained. The source files, specifications, manual
predictions, typed draws and rejection goals precede any C++ execution,
translation or proof attempt on these inputs.

| Family | New obligation | Independent fixed programs and expected results |
| --- | --- | --- |
| [RecordPair](record/spec.md) | Two inline array elements keep the predecessor of the first record high. Lower and equal offers preserve both. | [Tie and decline](record/record_a.cpp) 16, [independent histories](record/record_b.cpp) 9 |
| [Lag](lag/spec.md) | Two separately owned scalar nodes change roles as a sliding window. The third insertion expires just the first node. | [Initial and short](lag/lag_a.cpp) 17, [eviction with equal values](lag/lag_b.cpp) 23 |
| [Ticket](ticket/spec.md) | Acquire before retirement, transfer from a local, replace, clear, reject or recover. | [Cancel and recover](ticket/ticket_a.cpp) 67, [replace under a frame](ticket/ticket_b.cpp) 79 |
| [Redemption](paired/spec.md) | Consume one ticket only when the window is ready. The window and ticket have separate public states. | [Two samples](paired/redeem.cpp) 73 |

The three headers have no library includes. Each exports the constructor,
one mutator, one observer and destruction. Copying is deleted. Every
implementation claim requires a single realization supplying all four
laws for a linked program, including the user-visible transition and
reservation charges. Each open caller requires those contracts and an
exact result with full automatic cleanup. The link must instantiate
the same realizations and supply the checked header. The paired application
has two provider claims against one umbrella prefix. Require a separate
safety claim, execution witness and wrong-result control in every case.
The control deliberately asks for the next integer and must leave that
arithmetic obligation at the source location.

## Selection ledger

[inputs.py](inputs.py) expands the exact frozen inputs without invoking
the importer. It records theorem types, dependencies and all controls.
[selection.json](selection.json) pins 454 files including the generated
case manifest. Each group digest covers sorted file names, byte hashes,
lines and lexical counts. The expanded inputs contain 39 distinct C++
programs. There are 35 different bodies after normalizing local names,
whitespace and integer literals. These figures count byte and structural
diversity separately from the seven independently written callers.

The four [Ephyra streams](../../fuzz/examples/transfer.rs) each supplied
six [draws](draws.json) at seed 83712503 plus the two domain corners.
[streams.py](streams.py) produces the programs. [predictions.py](predictions.py)
uses abstract histories and allocation ordinals without reading emitted
statements. The journal distinguishes equal-valued live allocations and
requires a matching release for every acquisition, including on early exits.

* RecordPair varies a second object, equal or lower offers, a new leader
  and a possible repeated update. The oracle uses the maximum before the
  first occurrence of the final maximum.
* Lag varies integer declaration order, one to three samples, an early
  readiness check and a short-circuit test. Retain the last two samples.
* Ticket varies another live ticket, an initially empty destination,
  cancellation, reissue and short-circuit observations.
* Redemption varies declaration order, a short window, no admission,
  eviction and the tested guard order. The oracle uses sample count and
  admission plus the deadlines of the two most recent samples.

Every row is eligible. Each positive draw uses only nonnegative signed
literals, at most two independent objects and no cross-object aliases.
All payloads, comparisons and return codes fit both signed 32-bit integers
and the observed octet. Calls are sequenced across statements. No receiver
or argument evaluation mutates an operand of the same call. Short-circuit
order is significant and the observers preserve both public states.
All member reads follow initialization. Only null or an exclusively owned
live scalar allocation is deleted. The original target, available storage,
successful allocation and finite append-only slot bounds apply. Authorities
for an individual case are its specification, ordinary source and recorded
mathematical predictions. Every proof must cover all modeled choices.

## Expand the ledger

From the built checkout use an empty working directory. The measurement
tool requires Python. The external user verification path remains separate.

```sh
work=$(mktemp -d)
python3 -B transfer/round1/inputs.py "$work"
```

This writes `source` and `frozen` below the working directory. It compares
the rebuilt metadata with the committed selection and records the local
engine and importer identities. Keep this source snapshot unchanged.
The [attempt protocol](../../docs/FrameworkEvaluation.md) freezes the
proof files separately and preserves the first results before any repair.
