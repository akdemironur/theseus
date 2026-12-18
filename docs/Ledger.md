# Cleanup across interleaved object lifetimes

An automatic declaration of `x` followed by one of `y` gives the
lexical queue `[y, x]`. Explicitly destroying `x` starts its member
cleanup immediately. Its slot remains behind `y`. A failed placement
can roll back a newly completed member of `x` while `y` is still
alive. Successful repair of `x` leaves the queue in the same order.
[The translated retry case](FixtureProofs.md) exhibits both paths.

## What is observed

[Ledger.Walk](../Theseus/LedgerEvent.lean) labels each real `Step` with
`observe s t`. The labels come from instructions and the before and
after stores. `Walk.reaches` erases all observations. `of_reaches`
recovers a labelled path. `Walk.erase` projects exactly to the earlier
`RollbackTrace.Walk`, retaining member adoption and automatic entry.
That projection omits explicit entry.

| New event | Evidence on the transition |
| --- | --- |
| `registered t true` | A completed member temporarily acquires a lexical action. |
| `adopted t` | Initialization installs its destructor in the member block. |
| `registered t false` | The initial complete object acquires its lexical action. |
| `explicit a g` | Explicit destruction selects a binding and enters the destroying phase. |
| `reserved a g` | Placement creates generation `g` with the argument evaluation still ahead. |
| `started a g` | The replacement constructor enters after argument evaluation. |
| `published a g` | Commit makes the replacement live and returns its address. |
| `automatic t` | A named destructor enters through an actual cleanup instruction. |
| `retired a g` | A record ends or the retained slot becomes inactive. |

A ticket `t` carries address, generation and destructor name. Entry
uniqueness uses only address and generation. A different spelling or
destructor name cannot authorize a second entry for one lifetime.
These labels concern nontrivial record cleanup. Ordinary scalar cleanup
and user statements need not emit any label.

## Obligations at a cut

The [book](../Theseus/Ledger.lean) contains an ordered list of roots,
an active stack of adopted members, at most one provisional member
registration, and previously entered lifetime identities. Each root
has a ticket, phase and a saved stack of members. The provisional
registration is separate from the adopted stack until transfer.
The local check requires the provisional action and all waiting
lexical slots to occur in order in the actual scopes. It allows a
consumed action to remain physically present until scope expiration.
`valid_live` yields these facts, the phase and generation in the store,
and `RollbackTrace.Ready` for the active and saved member stacks.
The separate [roster check](../Theseus/OwnedRoster.lean) links each
waiting ticket to an actual automatic record and its exact scheduled
action. For a live root, every saved member is owned and every owned
record descendant has a matching ticket. The scalar descendants must
also be live, and reference fields must be bound to external integers.
This check prevents suspending one tree's unfinished cleanup under an
unrelated constructor-local declaration.

[Move](../Theseus/LedgerProof.lean) specifies a single update.
`post_sound` proves that every successful event update follows those
rules. `replay empty w` folds them over the given past observations.
It performs no evaluation of a program. The [prefix proof](../Theseus/CoreSafety.lean)
derives its success from the local verification conditions for every
actual path and successor.

* Adoption pushes on the active stack. Completion of a parent follows
  its descendants, so pushing that parent puts it before them.
  A later sibling similarly precedes the older subtree.
* Initial registration saves the stack in a new head slot. Publication
  saves it in the existing slot. Explicit entry retrieves that slot's
  stack while leaving the slot in place. Automatic root entry requires
  the active stack to be empty and consumes the head live root.
* An automatic member entry must consume the head of the active stack.
  Failed construction never issues a ticket for its incomplete parent.
  The completed prefix remains on the active stack for rollback.
  The protocol permits no retirement of a retained root with active
  members or an outstanding provisional registration.
* An ended slot can start another reservation, with generation increased
  by one. Failure during arguments retires a reserved slot. Failure
  during construction retires a constructing slot after rollback.
  Neither failure removes the lexical action.

## What follows for the actual history

[LedgerGeneration](../Theseus/LedgerGeneration.lean) proves that each
waiting root's generation equals the number of reservations at its
address. A live root agrees with its last publication, including initial
registration. `replay_order` recovers the lexical order by folding only
declarations and automatic root entries. `replay_unique` proves that
the projection of all entries, explicit and automatic, has no repeated
lifetime identity.

[LedgerOrder](../Theseus/LedgerOrder.lean) gives three complementary
forms of the cleanup guarantee.

1. `replay_conservation` holds at every cut. The multiset of issued
   identities equals the outstanding live queue together with the
   entries already observed. Issue occurs at adoption, initial root
   registration or placement publication. On normal return
   `replay_normal` gives a permutation of issues and entries, both
   duplicate-free. Modeled termination allows outstanding work.
2. `replay_frozen` recovers an actual publication cut for every live
   root and the exact member stack it saved. `replay_chronological`
   puts each saved stack and the active stack in reverse order of
   adoption across the entire history. These results impose no
   division of the program into construction and cleanup phases.
3. Within a segment of temporary member registrations and adoptions,
   `replay_build` prepends the reversed adoptions to the incoming stack.
   Within a segment of retirements and automatic entries,
   `replay_drain` gives `entries ++ remaining = incoming`.
   `replay_root_cleanup` identifies the incoming list just after root
   entry as its saved members followed by the older trees. The segment
   conditions belong to these local equations. The prefix theorem
   does not require the caller to classify an execution.

[LedgerCleanup](../Theseus/LedgerCleanup.lean) gives the relative order
across **any** interval. `replay_ordered` proves three subsequence
relations. The original lexical slots occur in order among automatic
dispatches and remaining slots. The active obligations and each live
tree's root and members occur in order among lifetime entries and the
remaining queue. These are separate lists because explicit destruction
can select an older root while a younger one remains alive. Other
objects can be added, repaired and released in between. On normal return
the remaining lists are empty. `Accepted.normal_cleanup` therefore gives
subsequences of actual dispatches and entries alone.

[Accepted.lexical_exit](../Theseus/LedgerExit.lean) takes a path to any
cut and a continuation of that same path to normal return. It finds a
later automatic entry for **every** outstanding lexical slot. At that
entry the slot is first, its generation is the reservation count so
far, and its last publication names precisely that generation. For a
slot already ended at the cut, the generation must strictly increase.
There is no promise of later cleanup on a path ending in modeled
termination.

## Replacement in the machine

[Accepted.explicit, reservation, constructor_entry and publication](../Theseus/LedgerSafety.lean)
recover the changes in the actual memory together with `SamePosition`.
This relation exhibits the identical younger and older lists on both
sides of each change. `Accepted.retirement` distinguishes immediate flat
retirement from the nested member actions followed by a retaining
guard. `Accepted.finish_retirement` proves the effect of that guard.
The proofs derive the [slot and transition facts](../Theseus/LedgerBoundary.lean)
from the instructions. They use the existing `ClassTransition` and
`TreeTransition` rules. [Binding parameters](../Theseus/LedgerCall.lean)
preserves pre-existing blocks and the caller's scope suffix.

The C++20 interpretation follows the [memory notes](Memory.md) and
[exception rules](Rollback.md). During reservation the retained address
can still designate storage. `Reservation.gap` excludes value access,
member selection and destructor entry there. The nested case also
establishes this restriction for all ordinary descendants. Publication
preserves the field blocks and checks completion throughout the nested
tree. This is a statement about transparent same-type replacement
in the modeled layout. Shared references carry no ownership, and these
results imply no independence of writes through them.

[Accepted.repaired_exit](../Theseus/CoreExit.lean) starts at the
explicit destruction instruction. It derives strict generation growth,
a publication between the two entries and the exact reservation count
at final dispatch on every normal continuation.
[Accepted.saved](../Theseus/CoreAccess.lean) follows an old by-value
field path across the intervening steps to a new publication. It
recovers the same address through the same field IDs and proves
dereference and loading of the current initialized integer.

[LedgerProtocol](../Theseus/LedgerProtocol.lean) projects the actual
events for each retained root. `replay_since_registration` derives
the original declaration and all subsequent changes up to a cut.
`replay_to_exit` follows the same address and destructor name until the
actual automatic call on normal return. The projection omits temporary
member registrations and adoptions. Those remain in the full ledger.
`Protocol.retry` derives the three possible starts of the projected
history from a gap.

| Observations starting with the next reservation | State before the remaining observations |
| --- | --- |
| Reserve, retire | Gap after argument failure |
| Reserve, start, retire | Gap after constructor failure |
| Reserve, start, publish | Live, with possible later explicit destruction |

Each row advances the generation by one. `Accepted.explicit_protocol`
connects this classification to the machine step and the original
slot. No sequence of attempt outcomes is passed to the checker.

Run `lake build Theseus.CoreLifetime` to check these results and their
dependencies.
