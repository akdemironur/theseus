"""Launch tasks. Keep names in the scope of their original Lean namespace."""

BASELINE = "8772193d19f1f150ca49e62bc7a63001c370762a"


class Family:
    def __init__(self, name, capability, sources, domain, resources, controls,
                 *, namespace=None, development=False):
        self.name = name
        self.capability = capability
        self.namespace = "Theseus." + (namespace or f"Library.{name}")
        self.inputs = sources
        self.domain = domain
        self.resources = resources
        self.controls = controls
        self.development = development
        self.rows = []

    def names(self, names):
        return [n if n.startswith("Theseus.") else f"{self.namespace}.{n}" for n in names.split()]

    def add(self, kind, shape, roots, *, client="", suffix="", match=False, tags="",
            adapters="", results=(), capability=None):
        sources = [p if "/" in p else f"examples/library/{p}"
                   for p in f"{self.inputs} {client}".split()]
        # Links and outcome facts are separate gates on the same inputs. They
        # are never counted again in either matched work denominator.
        corpus = "development" if self.development else ("comparison" if match else "preservation")
        row = dict(id=".".join(filter(None, [self.name.lower(), kind, suffix])),
                   family=self.name, capability=capability or self.capability, kind=kind,
                   corpus=corpus, shape=shape, tags=tags.split(), sources=sources,
                   domain=self.domain, resources=self.resources, theorems=self.names(roots),
                   controls=self.names(self.controls), adapters=self.names(adapters))
        if results:
            row["normal"] = list(results)
        self.rows.append(row)

    def body(self, shape, roots="implementation", **options):
        self.add("body", shape, roots, **options)

    def run(self, name, source, shape, results, caller, link, safe, witness, exact,
            *, match=False, adapters="", tags="", concurrent=False):
        if isinstance(results, int):
            results = (results,)
        options = dict(client=source, suffix=name, results=results, tags=tags)
        self.add("client", shape, caller, match=match, adapters=adapters, **options)
        self.add("link", shape, link, capability="linking", **options)
        self.add("adequacy", shape, safe, capability="concurrent safety" if concurrent
                 else "finite-prefix safety", **options)
        self.add("witness", shape, witness, capability="reachability", **options)
        self.add("outcome", shape, exact, capability="exact outcomes", **options)


def tasks():
    scalar = "Live initialized int reference, representable arithmetic, disjoint caller frame"
    safety = "Theseus.Logic.adequacy"
    logic = dict(namespace="Logic")
    tutorial = Family("Tutorial", "reference call", "award.hpp",
                      "Signed n with (n + 3) * 2 representable", scalar, "reject_old_score",
                      development=True)
    tutorial.body("Increment by three and return twice the result")
    tutorial.run("points", "points.cpp", "Return updated score plus bonus", 42, "caller",
                 "verified", "safe", "witness", "exact_result")
    tutorial.run("more", "points_more.cpp", "Same call shape at a new score", 72, "caller",
                 "more_verified", "more_safe", "more_witness", "more_exact_result",
                 tags="instantiation")
    yield from tutorial.rows

    for name, path, domain, shape, result in [
        ("Trial", "penalty", "Signed n with three times the distance from 20 representable",
         "Two-way difference with a framed fee", 27),
        ("Tariff", "Tariff/meter", "Nonnegative int with subtotal plus seven representable",
         "Two rates with a framed credit", 72),
        ("Dial", "Dial/dial", "1 through 12 inclusive", "Piecewise rotation called twice", 15),
    ]:
        trial = Family(name, "branch", f"Theseus/Trial/{path}.cpp", domain, scalar,
                       "exact_result", namespace="Trial" if name == "Trial" else f"Trial.{name}",
                       development=True)
        trial.body(shape)
        trial.run("", "", shape, result, "caller", "verified", safety, "witness", "exact_result")
        yield from trial.rows

    ref = Family("Reference", "reference update", "examples/reference.cpp",
                 "Signed n strictly below INT_MAX", scalar, "reference_exact overflow_unsafe", **logic)
    ref.body("Increment through a reference and load the result", "reference_bump bump_spec",
             match=True, tags="assignment bounds")
    ref.run("", "", "Add returned and stored values", 82, "reference_client",
            "reference_verified", safety, "reference_witness", "reference_exact", match=True)
    yield from ref.rows

    loops = Family("Loop", "counted loop", "tests/fixtures/logic/bump_many.cpp "
                   "tests/fixtures/logic/bump_many_prefix.cpp", "Nonnegative count and signed start, intermediate and result bounds under ManySpec",
                   "Referent, private counter and copied argument with cumulative room",
                   "bumpMany_exact bumpManyPrefix_exact", **logic)
    loops.body("Shared counted call loop with two update implementations",
               "many_spec loop_spec prefix_loop_spec")
    for name, prefix in [("assign", "bumpMany"), ("prefix", "bumpManyPrefix")]:
        loops.run(name, "", "Apply the counted operation", 42, "many_client",
                  prefix + "_verified", safety, prefix + "_witness", prefix + "_exact")
    yield from loops.rows

    guard = Family("Guard", "exception cleanup", "tests/fixtures/logic/restore.cpp",
                   "Signed n below INT_MAX and signed arguments a,b in Guard.Caller",
                   "Exact caller layout, live guard obligation, handler-safe continuation",
                   "restore_exact Guard.guard_invalidated", **logic)
    guard.body("Save and restore on return or throw",
               "Guard.constructor_spec Guard.destructor_spec Guard.attempt_verified",
               match=True, tags="throw return reference destruction")
    guard.run("", "", "Two postfix arguments with different observations", (79, 83),
              "restore_client", "restore_verified", safety, "restore_throw_witness restore_return_witness",
              "restore_exact", match=True, tags="argument-order handler")
    guard.add("cleanup", "Exactly one restoration event on every terminating path",
              "restore_exactly_once", capability="cleanup")
    yield from guard.rows

    counter = Family("Counter", "method call", "tests/fixtures/logic/counter.cpp",
                     "Signed receiver state under the Counter method contracts",
                     "Owned member cell and framed caller", "counter_exact", **logic)
    counter.body("Construct, increment and read", "Counter.ctor_spec Counter.inc_spec Counter.read_spec")
    counter.run("", "", "Update and read through the public interface", 42,
                "Counter.advance_client Counter.main_client", "counter_verified", safety,
                "counter_witness", "counter_exact")
    counter.add("cleanup", "Close the receiver scope", "Counter.Main.close_scope", capability="cleanup")
    yield from counter.rows

    reverse = Family("Reverse", "range reversal", "reverse.cpp",
                     "Arbitrary valid non-null int subrange, length ≤ INT_MAX, including empty",
                     "Owned slice, 3 + length / 2 private blocks, arbitrary frame", "wrong_result")
    reverse.body("Swap both ends until the middle", match=True, tags="subrange loop frame",
                 adapters="matches_program source_valid")
    reverse.run("", "", "Reverse twice and check a sentinel", 42, "Client.caller",
                "verified", "safe", "witness", "exact_result")
    reverse.add("cleanup", "Retire local arrays", "Client.cleanup", capability="cleanup")
    yield from reverse.rows

    queue = Family("Queue", "bounded FIFO", "queue.hpp",
                   "Initialized slice with capacity 1 through 2^30 and arbitrary legal histories",
                   "Disjoint output, caller-owned backing, fresh receiver and cumulative block room",
                   "wrongB exactA")
    queue.body("Construct, reject full pushes, pop by reference, observe size, destroy",
               "implementation certified", match=True, tags="complete-api wrap output segment")
    queue.run("a", "queue_a.cpp", "Check full and empty responses, drain across wrap", 0,
              "ClientA.caller", "verifiedA", "safeA", "witnessA", "exactA", match=True,
              tags="failure output-preserved short-circuit")
    queue.run("b", "queue_b.cpp", "Interleave pushes and pops and read the output", 20,
              "ClientB.caller", "verifiedB", "safeB", "witnessB", "exactB", match=True,
              tags="wrap output")
    queue.add("history", "Compose open calls", "Trace.run", capability="finite histories")
    queue.add("cleanup", "Return the borrow and unwind locals", "destroy_spec Client.sweep",
              capability="cleanup")
    yield from queue.rows

    dynamic = Family("Dynamic", "dynamic arrays", "reverse.hpp",
                     "Valid allocated subrange with a saved element",
                     "Successful allocation, whole-array ticket and element ownership", "wrong_result")
    dynamic.body("Instantiate the reverse contract at the linked header", "reverse_spec")
    dynamic.run("", "dynamic_reverse.cpp", "Allocate, reverse a slice, save and delete", 30,
                "Client.verify", "verified", "safe", "witness", "exact_result")
    dynamic.add("cleanup", "Delete the array and check allocation events", "Client.dispose event_witness",
                client="dynamic_reverse.cpp", capability="cleanup")
    yield from dynamic.rows

    rollback = Family("Rollback", "partial initialization", "array_rollback.cpp",
                      "Failure during array element construction",
                      "Successful storage acquisition and room for exception object", "wrong_result",
                      namespace="Library.Dynamic.Rollback")
    rollback.body("Propagate a throwing initializer", "rule")
    rollback.run("", "", "Catch the interrupted construction", 17, "verify", "verified",
                 "safe", "witness", "exact_result")
    rollback.add("cleanup", "Array reclaimed with live exception", "reclaimed exception_live event_witness",
                 capability="cleanup")
    yield from rollback.rows

    owner = Family("Unique", "unique ownership", "unique_int.hpp",
                   "Legal live or empty owners, including self-assignment",
                   "Separate owned targets, scalar deletion authority and local storage",
                   "reject_owning_source reject_old_destination")
    owner.body("Construct, adopt, move, get, release, reset, assign including self, destroy",
               match=True, tags="complete-api ownership transfer")
    owner.run("a", "unique_a.cpp", "Move construct, check source, return through live owner", 42,
              "Client.callerA", "verifiedA", "safeA", "witnessA", "exactA", match=True,
              adapters="entryA", tags="early-return cleanup")
    owner.run("b", "unique_b.cpp", "Move twice, self-assign, release, readopt and catch", 20,
              "Client.callerB", "verifiedB", "safeB", "witnessB", "exactB", match=True,
              adapters="entryB", tags="replacement handler")
    owner.add("cleanup", "Discharge disposal rights and observe order", "Flow.exactly_once historyA historyB",
              client="unique_a.cpp unique_b.cpp", capability="cleanup")
    yield from owner.rows

    linked = Family("IntList", "destructive traversal", "int_list.hpp",
                    "Finite lists of distinct nodes, repeated payloads permitted",
                    "Owned node footprints, separate output, allocation success and cumulative room",
                    "reject_unreversed reject_foreign_head reject_alias")
    linked.body("Construct, push, pop, reverse without allocation, clear and destroy",
                match=True, tags="complete-api identity recursion reclamation")
    linked.run("", "list.cpp", "Two independent lists, pop, reuse and unwind", 42,
               "Client.verify", "verified", "safe", "witness", "exact_result")
    linked.add("history", "Finite action sequences and unchanged identities",
               "Trace.run Ready.reverse_effect", capability="finite histories")
    linked.add("cleanup", "Exact node retirement", "Ready.clear_exact destroy_spec history",
               client="list.cpp", capability="cleanup")
    yield from linked.rows

    mini = Family("Mini", "transactional growth", "mini_vector.hpp",
                  "Legal copy and allocation budgets, positive requested capacity ≤ 1048576, contents fit",
                  "Owned vector, plan and tracked objects, legal input borrow, unwind-safe continuation, "
                  "9 * size + 24 free slots for Grow, API-specific room for callers",
                  "reject_early History.reject_previous")
    mini.body("Copy through an arbitrary failure index or commit and invalidate the old storage",
              "Grow.implementation", match=True, tags="rollback partial-init commit borrow")
    mini.body("Compose the complete launch caller surfaces", "implementation History.implementation",
              suffix="support")
    mini.run("rollback", "vector.cpp", "Check restored address, counters and reuse after two failures",
             42, "Caller.verify", "clientVerified", safety, "witness", "exactResult",
             match=True, adapters="clientEntry clientValid", tags="handler alias observation")
    mini.run("history", "history.cpp", "Mix growth, refusal, clear and capacity observations", 19,
             "History.verify", "History.clientVerified", "History.clientNormal",
             "History.witness", "History.exactResult", match=True,
             adapters="History.entry History.admissible History.valid", tags="finite-history handlers")
    mini.add("history", "Arbitrary admissible sequences and copy interruption",
             "History.sequence History.observe_failure History.Trace.rollback",
             capability="finite histories")
    mini.add("cleanup", "Invalidated old storage, rollback and final inventory",
             "Grow.Completed.invalidates Grow.refused_rollback Ready.destroy_exact History.Trace.no_leak",
             capability="cleanup")
    yield from mini.rows

    refs = Family("RefArray", "template exchange",
                  "ref_array.hpp ref_array_instances.hpp mini_vector.hpp",
                  "Selected int and tracked handle arrays at capacities two and four",
                  "Owned slots and caller-retained referents", "reject_mixed_model reject_wrong_order "
                  "reject_unchanged_numbers reject_unchanged_objects")
    refs.body("Swap endpoints without replacing the referents", "generic implementation")
    refs.run("numbers", "ref_a.cpp", "Exchange integer handles", 42, "Caller.Numbers.verify",
             "verifiedNumbers", "safeNumbers", "witnessNumbers", "exactNumbers")
    refs.run("objects", "ref_b.cpp", "Exchange tracked handles", 20, "Caller.Objects.verify",
             "verifiedObjects", "safeObjects", "witnessObjects", "exactObjects")
    refs.add("cleanup", "Expire scalar storage and unwind tracked objects",
             "Caller.Numbers.expire Caller.Objects.Context.cleanup", capability="cleanup")
    yield from refs.rows

    search = Family("Search", "generic search", "search.hpp search_selection.cpp",
                    "Valid search windows for selected signed and unsigned dictionaries",
                    "Borrowed subrange with per-mode slot bound and ordinary continuation",
                    "reject_late reject_outside reject_mixed_names")
    search.body("First match with pointer and cursor implementations", "generic implementation",
                match=True, tags="iterator early-exit frame")
    search.run("pointer", "search_pointer.cpp", "First repeated key inside the window", 1,
               "Caller.verify", "verifiedPointer", "safePointer", "witnessPointer", "exactPointer",
               match=True, adapters="entryPointer pointerConditions", tags="pointer")
    search.run("cursor", "search_cursor.cpp", "Miss with one earlier equal key outside the window", 2,
               "Caller.verify", "verifiedCursor", "safeCursor", "witnessCursor", "exactCursor",
               match=True, adapters="entryCursor cursorConditions", tags="cursor instantiation")
    search.add("cleanup", "Retire after borrowing", "Caller.cleanup Caller.reclaimed", capability="cleanup")
    yield from search.rows

    ring = Family("Ring", "upstream overwrite",
                  "third_party/ring-span-lite/include/nonstd/ring_span.hpp ring_selection.cpp",
                  "Default int ring, positive capacity ≤ 2^32, automatic entry ≤ 2^30",
                  "Live borrowed backing, nonempty for removal and access, valid traversal and slot room",
                  "reject_preserved_front reject_first_four Reached.reject_wrong_argument")
    ring.body("Selected ring and iterator operations, both push overloads")
    ring.run("window", "window.cpp", "Observe overwrite, drain and test emptiness", 20,
             "Client.callerWindow", "verifiedWindow", "safeWindow", "witnessWindow", "window_iff",
             match=True, adapters="Client.entryWindowBody", tags="literal short-circuit")
    ring.run("weighted", "weighted.cpp", "Fill across wrap then fold with increasing weights", 50,
             "Client.callerWeighted", "verifiedWeighted", "safeWeighted", "witnessWeighted", "weighted_iff",
             match=True, adapters="Client.entryWeightedBody weightedComparison",
             tags="algorithmic iterator loops named")
    ring.add("history", "Named and temporary sources", "Client.Mixed.sequence",
             capability="finite histories")
    ring.add("cleanup", "Iterator, ring and automatic storage teardown",
             "IteratorResult.destroy destroy_spec Client.destroy", capability="cleanup")
    yield from ring.rows

    cell = Family("Cell", "scoped synchronization", "cell.hpp",
                  "Canonical signed reference, including saturation, with two protected increments",
                  "Exclusive transfer, successful primitives and joins, finite paths without fairness",
                  "reject_overflow reject_lost changed_initial", namespace="Library.Concurrent.Cell")
    cell.body("Saturating update and protected worker rule", "implementation method",
              client="cell.cpp", match=True, tags="mutex transfer worker")
    cell.run("", "cell.cpp cell_runtime.cpp", "Start two workers then join and inspect", 2,
             "verify", "verified", "safety progress", "Witness.reaches Witness.blocked",
             "exactResult", concurrent=True)
    cell.add("cleanup", "Join before releasing local storage", "cleanup afterJoins",
             client="cell.cpp", capability="cleanup")
    yield from cell.rows

    fifo = Family("FIFO", "concurrent histories", "queue.hpp parallel.cpp parallel_runtime.cpp",
                  "Admissible worker scripts, one mutex, successful synchronization model",
                  "Certified queue, disjoint output, cumulative room and final recovery after joins",
                  "reject_deterministic changed_literal changed_output Witness.reject_changed",
                  namespace="Library.Concurrent.FIFO")
    fifo.body("Protected calls via the certified sequential implementation", "method")
    fifo.run("", "", "Two overlapping workers with alternative final sizes", (0, 1),
             "verify", "verified", "safety", "Witness.one Witness.zero Witness.delayed",
             "exactResult", concurrent=True)
    fifo.add("refinement", "Linearizability and responses for completed operations",
             "linearizable finished", capability="concurrent refinement")
    fifo.add("cleanup", "Recover the live store before final erasure", "clean", capability="cleanup")
    yield from fifo.rows
