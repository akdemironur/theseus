"""Print the types Lean infers in the program logic part of the audit."""
from pathlib import Path
import re
import subprocess

source = Path("tests/Audit.lean").read_text()
# Keep every import and the three explicit frame tests, omitting legacy
# print commands. Reuse the actual audit names and check them in Lean.
source = re.sub(r"^#print axioms (?!AllocationTrace\.|Framework\.|Applications\.|Logic\.|Trial\.|Header\.|Library\.).*\n", "", source, flags=re.M)
source = source.replace("#print axioms ", "#check ")
result = subprocess.run(["lake", "env", "lean", "--stdin"], text=True, input=source,
                        check=True, stdout=subprocess.PIPE)
print("""# Program logic signatures

These are Lean's inferred types for the program logic entries in
[Audit.lean](../tests/Audit.lean). The last three tests instantiate
the public frame rule inside the audit module. All preceding names
are exported by the indicated project modules. See [the guide](Logic.md)
for the contract definitions, assumptions and client files.

Regenerate after building with
`python3 scripts/logic_signatures.py > docs/LogicSignatures.md`.
""")
sections = {
    "Logic.allocate": "Interpretation and adequacy",
    "Framework.Definition.name": "Declaration selection and source verification",
    "Framework.While.atTest": "Ranked loops, method scopes and list reclamation",
    "Applications.Rebuild.temp_size": "Copy growth, exceptional rollback and commit",
    "Framework.Guarded.step": "Bounded FIFO methods on a borrowed buffer",
    "Framework.PrivatePointer.slot": "Owned and borrowed pointer members",
    "Framework.Automatic.Table.Inclusion.refl": "Composing lexical inventories and scalar exits",
    "Applications.Mixed.Chains.declare": "Heterogeneous automatic objects",
    "Framework.Automatic.Together.destroy": "Composition of independent tables",
    "Framework.Automatic.Class.DefaultCtor.start": "Abstract class contracts and representation laws",
    "Applications.Slots.size": "Projection of reference-array observers",
    "Applications.Seek.generic": "First match with pointers and record iterators",
    "Framework.Borrowed.Plain.transport": "Automatic clients of borrowed record protocols",
    "Framework.Pair.Allocation.start": "Allocating a two-member record and implementing a list",
    "Applications.SeekClient.callAt": "Automatic aggregate and iterator clients",
    "Framework.Automatic.Frame.nz": "Lexical clients of move-only resources",
    "Framework.Automatic.Expression.gate": "Short circuit over live resources",
    "Framework.Automatic.Expression.ordered": "Composition with a second interface",
    "Framework.Failure.job": "Unwinding partially constructed records",
    "Applications.Recovery.childFailure": "Member and constructor body failures",
    "Framework.Integral.Width": "Checked integral conversions and machine arithmetic",
    "Framework.Boundary.reason": "Termination and integer handlers",
    "Framework.Counted.prove": "Counted callback and public effect",
    "Framework.VC.Plan.run": "Explicit guard effects and loop cleanup",
    "Framework.VC.Effects.finish": "Checked transitions and loop conditions",
    "Applications.Circular.callerWindow": "Automatic span clients and checked iterator folds",
    "Framework.Fallthrough.resume": "Nested scope exit and conditional fallthrough",
    "Framework.Automatic.Table.symm": "Mixed scalar and object lifetimes in list clients",
    "Applications.Range.compare": "Matched source premises and implementation links",
    "Framework.Resumption.post": "Ordered initializer calls and restored-state handlers",
    "Applications.Owning.firstFile": "Generic owner callers and original link types",
    "Applications.Series.receiver": "Paired history contracts",
    "Applications.Reusing.supported": "Chaining two failed attempts and a successful relocation",
    "Framework.Renewal.Initializes.shape": "Replacing an object in its storage",
    "Framework.Store.assign": "Reference updates on arbitrary scalar stores",
    "Framework.Client.negative": "Source-directed reference clients",
    "Framework.Definition.operation": "Protected operations and concurrent clients",
    "Framework.Buffer.Caller.pointOther": "Automatic clients over local arrays",
    "Framework.Buffer.Frame.start": "Mutable ranges with scoped locals and ranked loops",
    "Framework.Activation.grant": "Activation frames and ordered cleanup",
    "Framework.Take.self": "Spatial matching, borrows and indexed statements",
    "Framework.Provides.empty": "Field expressions and reference outputs",
    "Framework.ExecList.run": "Scope cleanup and destruction",
    "Framework.construction": "Construction, local calls and restoration",
    "Framework.Order.Pair.ofEval": "Two argument orders with effects",
    "Logic.cellKey.inj": "Scalar permission rules",
    "Logic.Indexed.of_scalar": "Indexed memory and scalar lifetimes",
    "Logic.Indexed.eval_subscript": "Subscripts, slices and array ownership",
    "Logic.Indexed.region.split": "Live scalar regions and dynamic storage",
    "Library.Reverse.Client.cleanup_regions": "Dynamic reverse and allocation histories",
    "Library.Dynamic.Rollback.conditional": "Interrupted initialization and catch",
    "Logic.tickets.append": "Ownership transfers and move-only storage",
    "Library.IntList.linked": "List and upstream source identity",
    "Logic.tickets.extract": "Batch agreement, pointer comparison and effectful arguments",
    "Library.Unique.Target.bound": "Observation, release, replacement and moves",
    "Library.Unique.View.borrow": "Move-only contracts and linked witnesses",
    "Library.IntList.separated.reverse": "Reachability and recursive list ownership",
    "Library.Unique.Destructor.run": "Disposal and lexical cleanup",
    "Library.Unique.Fresh.pending": "Automatic destinations and constructor entry",
    "Library.IntList.erase.dead": "Popping and clearing owned nodes",
    "Logic.arithmetic_ulong": "Unsigned size operations and upstream calls",
    "Logic.VerifiedMain.normal": "Ordinary prefixes, call observations and record lifetimes",
    "Library.Unique.Fresh.complete": "Construction and transfer at declarations",
    "Library.Unique.Caller.read_get": "Client scopes, borrowing and return",
    "Library.IntList.Turn.ready": "List reversal, accounting and construction",
    "Library.Ring.Tag.construct": "Upstream tag lifetime and index normalization",
    "Library.Unique.Caller.discard": "Assignment, reset and release into a new owner",
    "Library.IntList.Destructor.run": "List ownership and arbitrary call streams",
    "Library.Ring.rotate": "Upstream index changes and overwrite model",
    "Library.Catch.issue": "Exception ownership, handler return and linked cleanup",
    "Library.ScalarExit.destroy": "Scalar teardown, list callers and MiniVector linkage",
    "Library.Unique.Caller.observe_empty": "Repeated observations and independent disposal witnesses",
    "Library.IntList.Caller.root": "List calls and early return",
    "Logic.Indexed.eval_index": "Typed indexing and pointer array ownership",
    "Library.IntList.Caller.script": "Independent list callers and exact results",
    "Logic.Indexed.issue_checked": "Ring overwrite rules and reached applications",
    "Logic.Stable.to": "Stable inventory on every intermediate step",
    "Library.Mini.grow_bounds": "Vector growth, pointer storage and references",
    "Library.Mini.Budget.initial_legal": "Failure counters and tracked object permissions",
    "Library.Search.linkPointer": "Search linkage and reachability",
    "Library.Ring.pop_front": "Ring removal and reached applications",
    "Logic.Indexed.eval_compound": "Compound assignment and controlled failures",
    "Library.Dynamic.PointerArray.entries.iff": "Vector resources and borrowed access",
    "Logic.Iter.Span.read": "Iterator ranges and cursor operators",
    "Library.Method.Direct.destroying": "Record deletion and observed destruction",
    "Library.Mini.Fresh.reserve": "Empty construction and in-capacity reserve",
    "Library.Ring.query_segment": "Upstream operations through a public view",
    "Library.Search.CursorSite.inspect": "Shared traversal and raw-pointer search",
    "Library.Method.leave_eq": "Scopes, reclamation and vector removal",
    "Library.Mini.Tracked.Build.start": "Construction, copy and failed allocation cleanup",
    "Library.LocalAggregate.Site.reserve": "Automatic records and shared search specialization",
    "Logic.Arguments.ctor3_last": "Pointer-pair construction of an upstream ring",
    "Logic.Indexed.finish_assign": "Side effects, fresh storage and in-capacity insertion",
    "Library.ScalarFields.actions": "Destruction and allocation refusal during growth",
    "Library.Ring.Held.preserve": "Borrowing, upstream destruction and literal calls",
    "Library.Search.RangeSite.prepare": "Independent callers of the search contracts",
    "Logic.Segment.reorder": "Argument order, copy schedules and rollback",
    "Library.Mini.Grow.prior": "Growth frames and vector ownership transfers",
    "Library.Ring.at_ref": "Upstream iterator access and movement",
    "Logic.Iter.Live.index": "Generic elements, references and region exchange",
    "Library.Mini.Fresh.reserve_record": "Automatic plans and tracked elements",
    "Library.Mini.Copy.Frame.unwindFrom": "Copy growth and caller-visible rollback",
    "Logic.Arguments.ctor2_first": "Returned iterators, materialization and exit",
    "Library.PointerLocal.delayed_init": "Pointer arrays and generic endpoint exchange",
    "Library.Catch.errorBatch.member": "Copy growth, commit and rollback",
    "Library.Mini.Tracked.update": "Tracked moves and self assignment",
    "Library.RefArray.Caller.prepare": "Generic array clients with automatic storage",
    "Library.Ring.IteratorResult.fresh": "Ring endpoints and history",
    "Logic.Indexed.Automatic.Site.reserveInt": "Sensor window and live locals",
    "Library.Catch.enter": "Integer handlers and mutable automatic variables",
    "Library.Mini.Caller.Observation.combine": "Vector caller frames and observations",
    "Library.Mini.PlanAt.setting": "Local plans, tracked objects and storage identity",
    "Library.Mini.Push.available": "Growth and in-place push with aliasing",
    "Library.Mini.Relocate.Frontier.extend": "Reservation with moves and exception rollback",
    "Library.Mini.Reserve.short": "Reservation with copies and wrapper frames",
    "Library.Ring.Client.callerWeighted": "Weighted iteration and mixed ring histories",
    "Logic.Segment.call3": "Call evaluation order",
    "Library.Concurrent.Verified.setup": "Concurrent adequacy and the protected integer",
    "Library.Concurrent.heap_exclusive": "Protected resources and operation refinement",
    "Library.Concurrent.FIFO.lookup_command": "Scripts, operations and FIFO clients",
    "Library.Concurrent.History.Legal.capacity": "History order and item identity",
    "Library.Concurrent.Race.Control.set_self": "Mutex discipline and happens-before",
    "Library.Concurrent.Returned.onward": "Recovering resources after join",
    "Library.Mini.Caller.verify": "Caller-owned storage and vector histories",
    "Library.Mini.History.FailureAt.charged": "Copy failures and transitions",
    "Library.Mini.History.Effect.refl": "Composition and rollback in vector histories",
    "Library.Queue.construct_certified": "Methods with operational segments",
    "Library.Tutorial.implementation": "A tutorial header with two callers",
    "Logic.Indexed.Certified.lift": "Certified method rules",
    "Library.Reverse.matches_program": "Reverse input and loop invariant",
    "Library.Reverse.Client.invoke": "Reversal clients and results",
    "Header.Linked.function": "Header linkage and FIFO model",
    "Logic.Indexed.Changes.refl": "Abstract methods, FIFO frames and field access",
    "Library.Queue.Inside.tail": "FIFO implementation and source call sites",
    "Logic.Batch.issue": "Record ownership, FIFO histories and independent clients",
    "Logic.Triple.lift": "Composition and source rules",
    "Logic.bump_body": "Integer contracts and shared loop",
    "Logic.Segment.enterDestructor": "RAII and exceptions",
    "Logic.Counter.representation": "Class representation and clients",
    "Logic.Tutorial.implementation": "Tutorial and independent programs",
    "Logic.reference_witness": "Witnesses and exact outcome sets",
    "Logic.bump_with_frame": "Explicit arbitrary frames in the audit",
}
for line in result.stdout.splitlines():
    if line.startswith("Theseus."):
        name = line.removeprefix("Theseus.").split()[0]
        if name in sections:
            if name != "Logic.allocate":
                print("```\n")
            print("## " + sections[name] + "\n\n```lean")
        elif name:
            print()
    print(line)
print("```")
