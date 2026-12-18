"""Black-box protocol, fuel, lifetime and source-location checks. No native UB oracle."""

from pathlib import Path
import os
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CLI = os.environ.get("THESEUS", ROOT / ".lake/build/bin/theseus")
EXAMPLES = {
    "order_load": 1, "order_load_id": 1, "order_fault_left": 42, "order_fault_right": 42,
    "return": 42, "value": 81, "reference": 82, "integers": 42, "loops": 17,
    "heap": 15, "roundtrip": 42, "temporary": 42, "raii": 42,
    "members": 42, "record_array": 42, "class_exception": 42, "union": 42, "unwind": 42, "inheritance": 42, "dispatch": 42,
    "member_array": 42, "member_array_cleanup": 42, "large_array_copy": 42,
    "zero_init": 42, "matrix": 42, "matrix_cleanup": 42,
    "local_matrix": 42, "heap_matrix": 42, "late_write": 42, "array_progress": 42,
    "default_cells": 42, "class_replacement": 42, "class_reference": 42,
    "class_order": 34, "tree_order": 34, "class_member_replacement": 42, "deleted_default": 42,
    "placement_retry": 42, "placement_default": 42, "placement_reference": 42,
    "local_identity": 42, "self_reference": 42, "retained_address": 42, "replacement": 42,
    "floating": 42, "specialization": 42, "constant": 42, "interleaving": 230,
    "rollback_reference": 42, "lifetime_trace": 42, "nested_rollback": 42,
    "empty_rows": 42, "heap_prefix": 42, "paren_aggregate": 42, "paren_array": 42,
    "recursive_lifetime": 42, "prvalue_argument": 42, "selected_lifetime": 42,
    "argument_conversion": 6, "standard_array": 42, "publication": 42,
    "whole_array_equality": 0, "argument_order": 1, "nested_calls": 27, "heap_object": 41, "defaults": 42, "member_addresses": 42,
}


def run_case(src, status, message, *flags):
    result = subprocess.run([CLI, *flags, src], cwd=ROOT, timeout=10,
                            text=True, capture_output=True)
    output = result.stdout.strip()
    if result.returncode != status or message not in output:
        raise AssertionError(f"{src} {flags}: wanted {status}, {message!r}, got {result}")
    if status in (0, 4) and output != message:
        raise AssertionError(result)
    return result


def main():
    for name, value in EXAMPLES.items():
        run_case(f"examples/{name}.cpp", 0, f"ok {value}")
    mod = run_case("examples/modules/main.cpp", 0, "ok 42", "--trace", "--module",
                   "examples/modules/counter.cppm")
    assert mod.stderr.count("rule initModule\n") == 1
    assert mod.stderr.count("rule initUnit\n") == 2
    saved = set()
    extra_checks = 0

    def check(src, status, message, *flags):
        nonlocal extra_checks
        result = run_case(src, status, message, *flags)
        # Re-running an example for its trace or probing the fuel limit
        # is an additional check, even when the input is a saved file.
        if src.startswith("examples/") or "--fuel" in flags:
            extra_checks += 1
        else:
            saved.add(src)
        return result

    check("tests/module_linkage/main.cpp", 0, "ok 42", "--module", "tests/module_linkage/m.cppm")
    check("tests/module_array/main.cpp", 0, "ok 42", "--module", "tests/module_array/m.cppm")
    for name in ["glvalue_base", "glvalue_comma", "glvalue_reversed"]:
        ref = check(f"tests/{name}.cpp", 0, "ok 42", "--trace")
        assert ref.stderr.count("rule markExtension\n") == 1
        assert ref.stderr.count("rule commitReference\n") == 1
    for name, value in [("glvalue_call", 42), ("glvalue_zero_offset", 2)]:
        ref = check(f"tests/{name}.cpp", 0, f"ok {value}", "--trace")
        assert "rule markExtension\n" not in ref.stderr
        assert ref.stderr.count("rule commitReference\n") == 1
    direct = check("tests/prvalue_result.cpp", 0, "ok 42", "--trace")
    selected = check("tests/prvalue_conditional.cpp", 0, "ok 42", "--trace")
    for trace in (direct.stderr, selected.stderr):
        assert trace.count("rule markExtension\n") == 1
        assert trace.count("rule promote\n") == 1
        assert trace.index("rule markExtension\n") < trace.index("rule promote\n")
    check("tests/extended_array.cpp", 0, "ok 42")
    check("tests/extended_order.cpp", 0, "ok 42")
    aborted = check("tests/extended_failure.cpp", 0, "ok 42", "--trace")
    assert aborted.stderr.count("rule markExtension\n") == 1
    assert aborted.stderr.count("rule catchException\n") == 1
    check("tests/extended_members.cpp", 0, "ok 42")
    check("tests/converted_reference.cpp", 0, "ok 6")
    check("tests/converted_throw.cpp", 0, "ok 11")
    early = check("tests/union_throw.cpp", 0, "ok 42", "--trace")
    late = check("tests/union_cleanup.cpp", 0, "ok 42", "--trace")
    assert early.stderr.count("rule commitUnion\n") == 1
    assert late.stderr.count("rule commitUnion\n") == 2
    assert late.stderr.rindex("rule commitUnion\n") < late.stderr.index("rule throwValue\n")
    check("tests/union_inactive.cpp", 3, "read of inactive union member")
    check("tests/memory_destroy_order.cpp", 3, "object outside its lifetime")
    check("tests/memory_const_token.cpp", 2, "integer token for pointer to const")
    check("fuzz/tests/differential/argument.cpp", 0, "ok 0")
    check("tests/indirect_reference.cpp", 0, "ok 0")
    check("tests/repeated_destruction.cpp", 3, "destructor already running")
    check("tests/member_layout.cpp", 0, "ok 1")
    check("tests/array_alias.cpp", 0, "ok 0")
    check("tests/throwing_exit.cpp", 0, "ok 42")
    check("tests/member_array_copy.cpp", 0, "ok 42")
    check("tests/member_array_progress.cpp", 0, "ok 42")
    check("tests/member_array_lifetime.cpp", 3, "object outside its lifetime")
    check("tests/member_array_throwing_destructor.cpp", 0, "ok 42")
    scalar = check("tests/large_array_scalar.cpp", 0, "ok 42", "--trace")
    assert scalar.stderr.count("rule copyScalar\n") == 65 + 34
    assert scalar.stderr.count("rule copyScalarDone\n") == 2
    throwing = check("tests/large_array_throw.cpp", 0, "ok 42", "--trace")
    assert throwing.stderr.count("rule copyClass\n") == 36
    assert "rule copyClassDone\n" not in throwing.stderr
    check("tests/zero_init_default.cpp", 0, "ok 42")
    check("tests/zero_init_bases.cpp", 0, "ok 42")
    check("tests/zero_init_elision.cpp", 0, "ok 42")
    check("tests/zero_init_list.cpp", 0, "ok 42")
    failed = check("tests/zero_init_throw.cpp", 0, "ok 42", "--trace")
    assert failed.stderr.count("rule valueConstruct\n") == 2
    assert failed.stderr.count("rule throwValue\n") == 1
    assert failed.stderr.count("rule catchException\n") == 1
    check("tests/matrix_defaults.cpp", 0, "ok 42")
    check("tests/matrix_pointers.cpp", 0, "ok 42")
    check("tests/matrix_references.cpp", 0, "ok 42")
    check("tests/matrix_progress.cpp", 0, "ok 42")
    cube = check("tests/matrix_cube.cpp", 0, "ok 42", "--trace")
    # Each owner has two planes with two rows each.
    assert cube.stderr.count("rule buildRow\n") == 2 * (2 + 2 * 2)
    assert cube.stderr.count("rule initRow\n") == 6
    assert cube.stderr.count("rule copyRow\n") == 6
    assert cube.stderr.count("rule copyScalar\n") == 12
    moved = check("tests/matrix_copy.cpp", 0, "ok 42", "--trace")
    assert moved.stderr.count("rule copyClass\n") == 16
    interrupted = check("tests/matrix_copy_throw.cpp", 0, "ok 42", "--trace")
    assert interrupted.stderr.count("rule copyClass\n") == 6
    assert interrupted.stderr.count("rule catchException\n") == 1
    check("tests/standalone_early.cpp", 0, "ok 42")
    check("tests/standalone_dtor.cpp", 0, "ok 42")
    planes = check("tests/standalone_cube.cpp", 0, "ok 42", "--trace")
    assert planes.stderr.count("rule listRows\n") == 1
    assert planes.stderr.count("rule buildRow\n") == 6
    assert planes.stderr.count("rule initRow\n") == 6
    assert planes.stderr.count("rule free\n") == 1
    local = check("tests/standalone_unwind.cpp", 0, "ok 3", "--trace")
    heap = check("tests/standalone_heap_unwind.cpp", 0, "ok 42", "--trace")
    for run, completed in [(local, 3), (heap, 4)]:
        assert run.stderr.count("rule attachElement\n") == completed
        assert run.stderr.count("rule catchException\n") == 1
        assert "rule rowsDone\n" not in run.stderr
    output = check("tests/local_array_output.cpp", 0, "ok 42", "--trace")
    assert output.stderr.count("rule uninit\n") == 3
    default = check("examples/default_cells.cpp", 0, "ok 42", "--trace").stderr.splitlines()
    assert [default[j+1] for j, rule in enumerate(default) if rule == "rule uninit"] == [
        "rule defaultArray", "rule initLocal", "rule initLocal"
    ]
    assert default.count("rule fillTail") == 1 and "rule storeItem" not in default
    check("tests/default_neighbor.cpp", 3, "read of indeterminate value")
    check("tests/local_array_progress.cpp", 0, "ok 42")
    recursive = check("tests/local_array_reentry.cpp", 0, "ok 42", "--trace")
    assert recursive.stderr.count("rule arrayDecl\n") == 9 + 4
    assert recursive.stderr.count("rule storeItem\n") == 3 * (9 + 4)
    prefix = check("tests/local_array_throw.cpp", 0, "ok 42", "--trace")
    assert prefix.stderr.count("rule attachElement\n") == 3
    assert prefix.stderr.count("rule catchException\n") == 1
    check("tests/inplace_paths.cpp", 0, "ok 42")
    reentry = check("tests/inplace_reentry.cpp", 0, "ok 42", "--trace")
    # Seven pending initializers per function, plus the pointer in each sum frame.
    assert reentry.stderr.count("rule decl\n") == 7 + 7
    assert reentry.stderr.count("rule uninit\nrule initLocal\n") == 7
    assert reentry.stderr.count("rule initLocal\n") == 7 + 7 + 7
    check("tests/inplace_loop.cpp", 0, "ok 42")
    for name in ["paren_order", "paren_ctor"]:
        check(f"tests/{name}.cpp", 0, "ok 1")
    for name in ["paren_defaults", "paren_failure", "paren_dmi", "paren_value"]:
        check(f"tests/{name}.cpp", 0, "ok 42")
    for name in ["paren_nested", "paren_nested_array"]:
        ref = check(f"tests/{name}.cpp", 0, "ok 42", "--trace")
        assert ref.stderr.count("rule markExtension\n") == 1
    short = check("tests/paren_dangling.cpp", 3, "outside its lifetime", "--trace")
    assert short.stderr.count("rule markExtension\n") == 1  # Outer only.
    alias = check("examples/class_reference.cpp", 0, "ok 42", "--trace").stderr.splitlines()
    assert alias.count("rule bind") == alias.count("rule register") == 2
    assert [r for r in alias if r.endswith("Class") or r in ("rule catchException", "rule throwValue")] == [
        "rule endClass", "rule retireClass", "rule placeClass", "rule throwValue",
        "rule retireClass", "rule catchException", "rule placeClass", "rule commitClass"]
    gap = check("tests/class_reference_gap.cpp", 3,
                "tests/class_reference_gap.cpp:12:16: object outside its lifetime", "--trace")
    assert "rule placeClass" in gap.stderr and "rule commitClass" not in gap.stderr
    nested = check("tests/class_reference_nested.cpp", 0, "ok 42", "--trace").stderr.splitlines()
    assert [r for r in nested if r.endswith("Class")] == [
        "rule placeClass", "rule placeClass", "rule commitClass", "rule commitClass"]
    pending = check("tests/class_reference_pending.cpp", 2,
                    "tests/class_reference_pending.cpp:12:17: invalid class lifetime transition", "--trace")
    assert pending.stderr.count("rule placeClass\n") == 2 and "rule commitClass" not in pending.stderr
    tree = check("examples/class_member_replacement.cpp", 0, "ok 42", "--trace").stderr.splitlines()
    assert [r for r in tree if r.endswith("Class") or r == "rule catchException"] == [
        "rule endClass", "rule retireClass", "rule finishClass", "rule placeClass",
        "rule retireClass", "rule finishClass", "rule catchException", "rule placeClass", "rule commitClass"]
    throwing = check("tests/class_member_throw.cpp", 0, "ok 42", "--trace").stderr.splitlines()
    assert [r for r in throwing if r.endswith("Class") or r in ("rule throwValue", "rule catchException")] == [
        "rule endClass", "rule retireClass", "rule throwValue", "rule finishClass",
        "rule catchException", "rule placeClass", "rule commitClass"]
    check("tests/class_member_gap.cpp", 3, "tests/class_member_gap.cpp:13:20: object outside its lifetime")
    for name, reason in [("noexcept", "a non-throwing function"), ("terminate", "cleanup during unwinding")]:
        trace = check(f"tests/class_member_{name}.cpp", 5, f"exception escaped {reason}", "--trace").stderr
        assert "rule finishClass" in trace and "rule catchException" not in trace
        if name == "terminate":
            assert trace.splitlines()[-1] == "rule throwValue", trace
    for context, expected in [("local", 1), ("member", 1), ("replacement", 23)]:
        tmp = check(f"tests/{context}_temporary_throw.cpp", 0, f"ok {expected}", "--trace").stderr.splitlines()
        start, end = tmp.index("rule throwValue"), tmp.index("rule catchException")
        assert "rule destroy" in tmp[start:end]
        if context == "replacement":
            assert tmp[start:end].count("rule finishClass") == 1
    for case, last in [("sibling", "throwValue"), ("object", "throwValue"),
                       ("rethrow", "rethrow"), ("bound", "allocateArray")]:
        stopped = check(f"tests/class_cleanup_{case}.cpp", 5,
                        "exception escaped cleanup during unwinding", "--trace").stderr.splitlines()
        assert stopped.count("rule destroy") == 1 and stopped[-1] == f"rule {last}"
        assert stopped.count("rule catchException") == (1 if case == "rethrow" else 0)
    caught = check("tests/class_cleanup_caught.cpp", 0, "ok 42", "--trace").stderr.splitlines()
    assert [r for r in caught if r in ("rule throwValue", "rule destroy", "rule catchException",
                                        "rule endCatch")] == [
        "rule throwValue", "rule destroy", "rule throwValue", "rule catchException",
        "rule endCatch", "rule destroy", "rule catchException", "rule endCatch"]
    # Each reference binding precedes its leaf's registration and adoption.
    # Only n is initialized as a complete local. Owner throws before registration.
    rollback = check("examples/nested_rollback.cpp", 0, "ok 42", "--trace").stderr.splitlines()
    escape = check("tests/nested_rollback_escape.cpp", 5,
                   "exception escaped cleanup during unwinding", "--trace").stderr.splitlines()
    common = ["initLocal", "beginCtor", "beginCtor", "initField", "register", "initField",
              "beginCtor", "initField", "register", "initField", "throwValue",
              "destroyMembers", "destroy", "applyBinary"]
    # Both destructor bodies write through n. The original handler sees
    # 40 followed by += 2. An escaping second throw ends at the first body.
    done = ["destroyMembers", "endObject", "destroy", "applyBinary", "destroyMembers",
            "endObject", "endObject", "catchException", "ret", "endCatch", "finish"]
    relevant = set(common + done)
    for trace, tail in [(rollback, done), (escape, ["throwValue"])]:
        assert [name for line in trace if (name := line.removeprefix("rule ")) in relevant] == common + tail
    assert escape[-1] == "rule throwValue"
    # Throwing in the next argument leaves exactly the preceding members
    # eligible for cleanup. The attempted leaf never enters its constructor.
    adopt = ["beginCtor", "initField", "register", "initField"]
    dispatch = ["destroy", "applyBinary", "destroyMembers", "endObject"]
    for leaf, count in [("first", 0), ("last", 1)]:
        trace = check(f"tests/rollback_before_{leaf}.cpp", 0, f"ok {2 * count}", "--trace")
        projected = [name for line in trace.stderr.splitlines()
                     if (name := line.removeprefix("rule ")) in relevant]
        assert projected == (["initLocal", "beginCtor"] + count * adopt +
                             ["throwValue", "destroyMembers"] + count * dispatch +
                             ["endObject", "catchException", "ret", "endCatch", "finish"]), projected
    rebuilt = check("examples/class_replacement.cpp", 0, "ok 42", "--trace").stderr.splitlines()
    assert rebuilt.count("rule register") == rebuilt.count("rule commitClass") == 1
    assert rebuilt.count("rule beginCtor") == 3
    assert [r for r in rebuilt if r.endswith("Class") or r == "rule catchException"] == [
        "rule endClass", "rule retireClass", "rule placeClass", "rule retireClass",
        "rule catchException", "rule placeClass", "rule commitClass"]
    dtor = check("tests/class_destructor_retry.cpp", 0, "ok 42", "--trace").stderr.splitlines()
    assert dtor.index("rule endClass") < dtor.index("rule throwValue") < dtor.index("rule retireClass")
    assert dtor.index("rule retireClass") < dtor.index("rule catchException") < dtor.index("rule placeClass")
    assert dtor.count("rule commitClass") == dtor.count("rule register") == 1
    check("tests/class_argument_order.cpp", 0, "ok 12")
    copies = check("tests/class_copy_order.cpp", 0, "ok 7", "--trace").stderr.splitlines()
    assert copies.count("rule register") == 3
    assert [r for r in copies if r.endswith("Class")] == ["rule placeClass", "rule commitClass"] * 2
    check("tests/class_owed.cpp", 3, "tests/class_owed.cpp:6:3: destruction outside its lifetime")
    owed = check("tests/class_owed_unwind.cpp", 3,
                 "tests/class_owed_unwind.cpp:16:5: destruction outside its lifetime",
                 "--trace").stderr.splitlines()
    assert owed.count("rule register") == owed.count("rule retireClass") == 2
    assert "rule catchException" not in owed and "rule commitClass" not in owed
    # The more recent local and its field finish before the missing call.
    assert owed[-3:] == ["rule endObject", "rule barrier", "rule destroy"]
    bare = check("examples/placement_default.cpp", 0, "ok 42", "--trace").stderr.splitlines()
    assert bare.count("rule placeDefault") == bare.count("rule place") == 1
    start = bare.index("rule placeDefault")
    assert bare[start+1:start+3] == ["rule initLocal", "rule push"]
    assert bare.count("rule commitPlacement") == 1 and "rule abortPlacement" not in bare
    empty_read = check("tests/placement_indeterminate.cpp", 3, "read of indeterminate value", "--trace")
    assert empty_read.stderr.count("rule placeDefault\n") == 1
    assert "rule commitPlacement" not in empty_read.stderr
    retry = check("examples/placement_retry.cpp", 0, "ok 42", "--trace").stderr.splitlines()
    assert retry.count("rule place") == 2
    assert retry.count("rule commitPlacement") == retry.count("rule abortPlacement") == 1
    abort = retry.index("rule abortPlacement")
    assert retry.index("rule place") < retry.index("rule throwValue") < abort
    assert abort < retry.index("rule catchException") < retry.index("rule place", abort)
    commit = retry.index("rule commitPlacement")
    assert retry[commit+1:commit+3] == ["rule initLocal", "rule push"]
    selected = check("examples/placement_reference.cpp", 0, "ok 42", "--trace").stderr.splitlines()
    assert [rule for rule in selected if rule in {
        "rule cond", "rule endInt", "rule place", "rule abortPlacement", "rule catchException",
        "rule commitPlacement"
    }] == ["rule cond", "rule endInt", "rule place", "rule abortPlacement", "rule catchException",
           "rule place", "rule commitPlacement"]
    pending = check("tests/placement_reference_pending.cpp", 2, ":6:19: invalid scalar lifetime transition",
                    "--trace").stderr.splitlines()
    assert pending.count("rule place") == 2 and "rule commitPlacement" not in pending
    nested = check("tests/placement_nested.cpp", 0, "ok 42", "--trace").stderr.splitlines()
    split = nested.index("rule catchException")
    assert nested[:split].count("rule place") == nested[:split].count("rule abortPlacement") == 2
    assert "rule commitPlacement" not in nested[:split] and "rule abortPlacement" not in nested[split:]
    assert nested[split:].count("rule place") == nested[split:].count("rule commitPlacement") == 2
    for name in ["placement_read", "placement_failed", "placement_reference_read"]:
        bad = check(f"tests/{name}.cpp", 3, "outside its lifetime", "--trace").stderr.splitlines()
        assert bad.count("rule place") == 1 and "rule commitPlacement" not in bad
        assert bad.count("rule abortPlacement") == (1 if name == "placement_failed" else 0)
    rollback = check("tests/rollback_order.cpp", 0, "ok 42", "--trace").stderr.splitlines()
    assert rollback.count("rule attachElement") == rollback.count("rule markExtension") == 1
    assert rollback.index("rule attachElement") < rollback.index("rule throwValue")
    assert "rule arrayDone" not in rollback and "rule promote" not in rollback
    empty = check("examples/empty_rows.cpp", 0, "ok 42", "--trace").stderr.splitlines()
    assert empty.count("rule startArray") == empty.count("rule arrayDone") == empty.count("rule free") == 1
    assert not {"rule beginCtor", "rule buildRows", "rule arrayItem", "rule arrayFill"} & set(empty)
    heap = check("examples/heap_prefix.cpp", 0, "ok 42", "--trace").stderr.splitlines()
    assert heap.count("rule newArray") == heap.count("rule allocateArray") == 1
    assert heap.count("rule storeItem") == 2
    assert (heap.index("rule allocateArray") < heap.index("rule storeItem")
            < heap.index("rule fillTail") < heap.index("rule publishArray") < heap.index("rule free"))
    for name in ["array_bound_throw", "array_bound_rethrow", "array_negative"]:
        reject = check(f"tests/{name}.cpp", 0, "ok 42", "--trace").stderr.splitlines()
        assert reject.count("rule allocateArray") == 1
        assert not {"rule call", "rule storeItem", "rule startArray", "rule publishArray"} & set(reject)
        assert reject.count("rule catchException") == (2 if name == "array_bound_rethrow" else 1)
    for name in ["heap_omitted_row", "heap_explicit_default", "heap_failed_row"]:
        check(f"tests/{name}.cpp", 0, "ok 42")
    # Only calls to Trace::push are present. The successful element is
    # attached before the next attempt. The fifth call occurs during
    # unwind, before entering the handler, and no arrayDone can occur.
    history = check("examples/lifetime_trace.cpp", 0, "ok 42", "--trace").stderr.splitlines()
    visible = {"arrayDecl", "arrayItem", "arrayDone", "beginCtor", "attachElement",
               "call", "throwValue", "catchException", "finish"}
    assert [name for line in history if (name := line.removeprefix("rule ")) in visible] == [
        "arrayDecl", "arrayItem", "beginCtor", "call", "call", "attachElement",
        "arrayItem", "beginCtor", "call", "call", "throwValue", "call",
        "catchException", "finish",
    ]
    for name in ["heap_braced_failure", "heap_runtime_failure"]:
        check(f"tests/{name}.cpp", 0, "ok 3")
    suffix = check("tests/heap_suffix_throw.cpp", 0, "ok 42", "--trace").stderr.splitlines()
    assert suffix.count("rule attachElement") == 2 and suffix.count("rule arrayFill") == 1
    assert "rule arrayDone" not in suffix and "rule free" not in suffix
    check("tests/inplace_aggregate.cpp", 0, "ok 42")
    check("tests/inplace_temporary.cpp", 0, "ok 42")
    # The scalar is initialized before full-expression cleanup (D26).
    cleanup = check("tests/inplace_scalar_cleanup.cpp", 0, "ok 42", "--trace")
    assert cleanup.stderr.index("rule initLocal\n") < cleanup.stderr.index("rule destroy\n")
    for source, started in [("tests/inplace_argument_throw.cpp", 0), ("tests/inplace_throw.cpp", 2)]:
        failed = check(source, 0, "ok 42", "--trace")
        assert failed.stderr.count("rule beginCtor\n") == started
        assert failed.stderr.count("rule initLocal\n") == 1  # only the counter
        assert failed.stderr.count("rule throwValue\n") == 1
        assert failed.stderr.count("rule catchException\n") == 1
    check("tests/inplace_base_active.cpp", 0, "ok 42")
    check("tests/inplace_base_branch.cpp", 0, "ok 42")
    check("tests/inplace_base_joint.cpp", 0, "ok 42")
    check("tests/inplace_base_teardown.cpp", 0, "ok 42")
    check("tests/inplace_base_cross.cpp", 3, "outside its lifetime")
    check("tests/inplace_base_expired.cpp", 3, "outside its lifetime")
    base = check("tests/inplace_base_throw.cpp", 0, "ok 42", "--trace")
    # Only the base completes, so only its destructor adds to the counter.
    assert base.stderr.count("rule register\n") == 1
    assert base.stderr.count("rule catchException\n") == 1
    # The rethrow crosses its own marker, so only two of the three
    # catches execute the exit instruction. The exception is built once.
    ticket = check("examples/class_exception.cpp", 0, "ok 42", "--trace")
    assert ticket.stderr.count("rule throwValue\n") == 1
    assert ticket.stderr.count("rule rethrow\n") == 2
    assert ticket.stderr.count("rule catchException\n") == 3
    assert ticket.stderr.count("rule endCatch\n") == 2
    check("tests/exception_matching.cpp", 0, "ok 42")
    check("tests/exception_return.cpp", 0, "ok 42")
    check("tests/exception_dtor_rethrow.cpp", 0, "ok 42")
    check("tests/exception_choice.cpp", 0, "ok 1")
    check("tests/exception_copy.cpp", 2, "simple implicit trivial copy")
    check("tests/retained_base.cpp", 0, "ok 42")
    check("tests/retained_heap.cpp", 0, "ok 42")
    check("tests/retained_intermediate.cpp", 3, "outside its lifetime")
    check("tests/retained_inner.cpp", 3, "outside its lifetime")
    for case in ("retained_pending", "retained_pending_member", "retained_argument", "retained_dtor_throw"):
        check(f"tests/{case}.cpp", 0, "ok 42")
    check("tests/retained_matrix.cpp", 0, "ok 47")
    literal = "examples/return.cpp"
    trace = check(literal, 0, "ok 42", "--trace").stderr.splitlines()
    if not trace or trace[-1] != "rule finish" or "rule lit" not in trace:
        raise AssertionError(trace)
    check(literal, 4, "fuel", "--fuel", "0")
    check(literal, 4, "fuel", "--fuel", str(len(trace) - 1))
    check(literal, 0, "ok 42", "--fuel", str(len(trace)))
    copying = check("tests/large_array_fuel.cpp", 4, "fuel", "--trace", "--fuel", "200")
    steps = copying.stderr.splitlines()
    assert len(steps) == 200 and steps.count("rule copyScalar") > 1
    assert "rule copyScalarDone" not in steps and "rule finish" not in steps
    building = check("tests/matrix_fuel.cpp", 4, "fuel", "--trace", "--fuel", "100")
    steps = building.stderr.splitlines()
    assert len(steps) == 100 and steps.count("rule buildRow") > 1
    assert "rule rowsReady" not in steps and "rule finish" not in steps
    aggregate = "struct R{int n;R(){}};struct O{R r[2];};"
    matrix = "struct M{int a[2][3];};"
    records = "struct C{int n;};struct M{C a[2][2];};"
    samples = [
        ("int main(){int n=0;auto p=new int[n](1);delete[] p;}", 5, "no matching handler"),
        ("int main(){int n=0;int* p=new int[n]();int v=p[0];delete[] p;return v;}", 3, "out-of-bounds"),
        ("int main(){int n=-1;auto p=new int[static_cast<unsigned long>(n)]();delete[] p;}",
         2, "abstract allocation limit"),
        ("int fail(){throw 1;} int main(){unsigned long n=4294967296ul;try{auto p=new int[n]{fail()};"
         "delete[] p;}catch(...){return 0;}}", 2, "abstract allocation limit"),
        ("int main(){int n=1;auto p=new int[n];return p[0];}", 3, "indeterminate"),
        ("int main(){int n=2;auto p=new int[n](42);delete[] p;return p[0];}", 3, "outside its lifetime"),
        ("int main(){int n=-1;auto p=new int[static_cast<unsigned>(n)](42);"
         "int v=p[0]+p[4294967294u];delete[] p;return v;}", 0, "ok 42"),
        (matrix + "int main(){M m{18,2,1,21};"
         "return m.a[0][0]+m.a[0][1]+m.a[0][2]+m.a[1][0]+m.a[1][2];}", 0, "ok 42"),
        (matrix + "int main(){M m;m.a[1][2]=42;return m.a[1][2];}", 0, "ok 42"),
        (matrix + "int main(){M m{};int (*p)[3]=m.a;++p;(*p)[1]=42;"
         "return p==&m.a[1]?m.a[1][1]:1;}", 0, "ok 42"),
        (matrix + "int main(){M m{};int (*p)[3]=m.a;"
         "unsigned long t=reinterpret_cast<unsigned long>(p+1);"
         "int (*q)[3]=reinterpret_cast<int (*)[3]>(t);(*q)[2]=42;return m.a[1][2];}",
         0, "ok 42"),
        (matrix + "int main(){const M& m=M{{{42}}};return m.a[0][0]+m.a[1][2];}",
         0, "ok 42"),
        ("struct M{int* a[2][3];};int main(){int n=41;M m{{{&n}}};"
         "M c=m;++*c.a[0][0];return !c.a[1][1]?n:1;}", 0, "ok 42"),
        ("struct M{int a[2][3],b[3];};int main(){M m{};"
         "return m.a+2==&m.b && m.a[1]+3==m.b?42:1;}", 0, "ok 42"),
        (records + "int main(){M m{};return m.a[0]+2==m.a[1]?42:1;}", 0, "ok 42"),
        # One-past a row can compare equal to the start of the next row.
        # Dereferencing it or subtracting pointers from different rows is UB.
        (matrix + "int main(){M m{};return m.a[0][3];}", 3, "out-of-bounds"),
        (matrix + "int main(){M m{};return m.a[2][0];}", 3, "out-of-bounds"),
        (matrix + "int main(){M m{};return m.a[1][-1];}", 3, "pointer arithmetic outside array"),
        (matrix + "int main(){M m{};return m.a[1]-m.a[0];}", 3, "across objects"),
        (matrix + "int main(){M m{};return m.a[1]-(m.a[0]+3);}", 3, "across objects"),
        (matrix + "int main(){M m{};int (*p)[2][3]=&m.a;return p[1][0][0];}",
         3, "out-of-bounds"),
        ("struct M{int a[2][2][3];};int main(){M m{};return m.a[1]-m.a[0];}",
         3, "across objects"),
        (matrix + "int main(){int (*p)[3]=nullptr;{M m{};p=m.a;}return p[0][0];}",
         3, "outside its lifetime"),
        (matrix + "int main(){M* m=new M{};int* p=m->a[1]+2;delete m;return *p;}",
         3, "outside its lifetime"),
        ("struct M{int a[2][3];~M(){}};const int* data(const int (&row)[3]){return row;}"
         "int main(){const int* p=data(M{{{42}}}.a[0]);return *p;}", 3, "outside its lifetime"),
        (matrix + "int main(){M m;m.a[1][0]=42;return m.a[0][0];}", 3, "indeterminate"),
        (records + "int main(){C* p=nullptr;{M m{};p=&m.a[1][0];}return p->n;}",
         3, "outside its lifetime"),
        (records + "int main(){M m{};return m.a[0][2].n;}", 3, "out-of-bounds"),
        ("int main(){int a[2][3]{};return a[1][2];}", 0, "ok 0"),
        ("int main(){int (*p)[3]=new int[2][3]();int v=p[1][2];delete[] p;return v;}",
         0, "ok 0"),
        ("int main(){int a[2][3];a[1][2]=42;return a[1][2];}", 0, "ok 42"),
        ("int main(){int a[][3]={18,1,2,21};return a[0][0]+a[0][1]+a[0][2]+a[1][0]+a[1][2];}",
         0, "ok 42"),
        ("int main(){const int (&a)[2][3]={{18,1},{2,21}};"
         "return a[0][0]+a[0][1]+a[1][0]+a[1][1]+a[1][2];}", 0, "ok 42"),
        ("int main(){int n=2;auto p=new int[n][3];p[1][2]=42;int v=p[1][2];"
         "delete[] p;return v;}", 0, "ok 42"),
        ("int main(){int n=4;auto p=new int[n][3]{{1},{2}};"
         "int v=p[0][0]+p[0][1]+p[1][0]+p[3][2];delete[] p;return v+39;}", 0, "ok 42"),
        ("int main(){auto p=new int[][2]{{42},{1}};int v=p[0][0]+p[1][1];"
         "delete[] p;return v;}", 0, "ok 42"),
        ("int main(){int n=0;auto p=new int[n][2]();delete[] p;return 42;}", 0, "ok 42"),
        ("struct C{int n;C(){n+=21;}};struct O{C c;};"
         "int main(){int n=2;auto p=new O[n][2]();int v=p[0][1].c.n+p[1][0].c.n;"
         "delete[] p;return v;}", 0, "ok 42"),
        # Complete mutable int locals can also be selected through a reference.
        ("#include <new>\nint main(){int x=1;int* p=&x;auto t=(unsigned long)p;"
         "::new (&x) int{42};return *(int*)t;}", 0, "ok 42"),
        ("#include <new>\nint main(){int x=1;int& r=x;{::new (&x) int{42};}return r;}", 0, "ok 42"),
        ("#include <new>\nint main(){int x=42;::new (&x) int(x);return x;}", 3, "outside its lifetime"),
        ("#include <new>\nint main(){int x=(::new (&x) int(42),0);return x;}", 2,
         "invalid scalar lifetime transition"),
        ("int main(){using I=int;int x=1;x.~I();x.~I();}", 2, "invalid scalar lifetime transition"),
        ("int main(){using I=int;int x=1;int* p=&x;x.~I();return *p;}", 3, "outside its lifetime"),
        ("int main(){using I=int;int x=1;int& r=x;x.~I();r=42;}", 3, "outside its lifetime"),
        # Taking an address or binding a reference does not read the value.
        ("int main(){int n;int& r=n;r=42;return n;}", 0, "ok 42"),
        ("int main(){bool b;unsigned n;double d;float f;b=true;n=40;d=1.0;f=1.0f;"
         "return b?n+int(d+f):1;}", 0, "ok 42"),
        ("int main(){int n;int* p[2];p[1]=&n;*p[1]=42;return n;}", 0, "ok 42"),
        ("int main(){int a[3];int (*p)[3]=&a;(*p)[2]=42;return a[2];}", 0, "ok 42"),
        ("int main(){int n;int* p;p=nullptr;return p?n:42;}", 0, "ok 42"),
        ("int main(){int n;return n;}", 3, "indeterminate"),
        ("int main(){int n;int& r=n;return ++r;}", 3, "indeterminate"),
        ("int main(){int* p;return p==nullptr;}", 3, "indeterminate"),
        ("int main(){bool b;return b?42:1;}", 3, "indeterminate"),
        ("int main(){double d;return int(d);}", 3, "indeterminate"),
        ("int main(){int a[3];a[0]=42;return a[1];}", 3, "indeterminate"),
        ("int main(){int* p[2];p[0]=nullptr;return !p[1];}", 3, "indeterminate"),
        ("int main(){int* p;{int a[3];a[1]=42;p=a+1;}return *p;}",
         3, "outside its lifetime"),
        # Each completed element is available to the following initializers.
        ("int main(){int a[2][2]{{18,a[0][0]+1},{a[0][1]+1,a[1][0]+1}};"
         "return a[1][1]*2;}", 0, "ok 42"),
        ("int main(){int a[4]{21,a[0]};return a[0]+a[1]+a[2]+a[3];}", 0, "ok 42"),
        ("int take(int*& p,int& v){p=&v;return ++v;}"
         "int main(){int* p;int a[2]{20,take(p,a[0])};return p==a?*p+a[1]:1;}",
         0, "ok 42"),
        ("int main(){int n=42;int* p[2]{&n,p[0]};return *p[1];}", 0, "ok 42"),
        ("struct T{int& n;~T(){++n;}};int read(const T& t){return t.n;}"
         "int main(){int a[3]{20,read(T{a[0]}),a[0]};return a[0]+a[2]+1;}", 0, "ok 42"),
        # A future element's address may be saved. Its value is inaccessible
        # until that element has been initialized, including through an alias.
        ("int main(){int* p;int a[3]{40,(p=&a[2],2),a[0]+a[1]};"
         "return p==a+2?*p:1;}", 0, "ok 42"),
        ("int save(int*& p,int& v){p=&v;return 2;}"
         "int main(){int* p;int a[2][2]{{40,save(p,a[1][0])},{a[0][0]+a[0][1]}};"
         "return p==a[1]?*p:1;}", 0, "ok 42"),
        ("struct X{int n;};int main(){X* p;X a[2]{{(p=&a[1],40)},{a[0].n+2}};"
         "return p==a+1?p->n:1;}", 0, "ok 42"),
        ("struct X{int n;X* self;X(int v,X* p):n(v),self(p){}};"
         "int main(){X a[2]{{40,&a[0]},{a[0].n+2,&a[1]}};"
         "return a[1].self==a+1?a[1].n:1;}", 0, "ok 42"),
        ("struct X{int n;int value(){return 42;}};"
         "int main(){X a[2]{{a[1].value()},{21}};return a[0].n;}", 3, "outside its lifetime"),
        ("struct O{int a[2][1];O():a{{a[1][0]=21},{a[0][0]}}{}};"
         "int main(){O o;return o.a[0][0]+o.a[1][0];}", 3, "outside its lifetime"),
        ("int main(){int a[2]{a[1]=21,a[0]};return a[0]+a[1];}",
         3, "outside its lifetime"),
        ("int main(){int a[2]{a[0]=21,a[0]};return a[0]+a[1];}",
         3, "outside its lifetime"),
        ("int set(int& n){n=21;return n;}"
         "int main(){int a[2]{set(a[1]),a[0]};return a[0]+a[1];}",
         3, "outside its lifetime"),
        ("int main(){int a[2][1]{{a[1][0]=21},{a[0][0]}};return a[0][0]+a[1][0];}",
         3, "outside its lifetime"),
        ("int main(){int a[3]{a[1],42,43};return a[0];}", 3, "outside its lifetime"),
        ("int main(){int a[2][2]{{a[1][0],1},{42,2}};return a[0][0];}",
         3, "outside its lifetime"),
        ("struct X{int n;};int main(){X a[2]{{a[1].n},{42}};return a[0].n;}",
         3, "outside its lifetime"),
        ("int main(){int a[2]{1,a[2]};return a[1];}", 3, "out-of-bounds"),
        # The name designates fresh storage even while its initializer runs.
        ("int main(){int x=false?x:42;return x;}", 0, "ok 42"),
        ("int main(){int x=40;int* p=&x;{int x=&x==p?1:*p+2;return x;}}", 0, "ok 42"),
        ("int main(){int n=42;int** slot;int* p=(slot=&p,&n);return *slot==p?**slot:1;}",
         0, "ok 42"),
        ("struct C{int n;C(C* p):n(p==this?42:1){}};C* addr(C& x){return &x;}"
         "int main(){C c(addr(c));return c.n;}", 0, "ok 42"),
        ("struct B{int n;B(int v):n(v){}};struct C:B{int m;int add(){return n+2;}"
         "C(C* p):B(40),m(p==this?add():1){}};int main(){C c(&c);return c.m;}",
         0, "ok 42"),
        ("int main(){int x=x;return x;}", 3, "outside its lifetime"),
        ("int main(){int x=42;{int x=x;return x;}}", 3, "outside its lifetime"),
        ("int main(){int x=(x=42);return x;}", 3, "outside its lifetime"),
        ("int read(int* p){return *p;}int main(){int x=read(&x);return x;}",
         3, "outside its lifetime"),
        ("int set(int& x){x=42;return 1;}int main(){int x=set(x);return x;}",
         3, "outside its lifetime"),
        ("int main(){int* p=p;return p==nullptr;}", 3, "outside its lifetime"),
        ("int* set(int*& p,int* q){p=q;return q;}int main(){int n=42;int* p=set(p,&n);"
         "return *p;}", 3, "outside its lifetime"),
        ("int main(){int* p;{int n=(p=&n,42);}return *p;}", 3, "outside its lifetime"),
        ("int fail(int*& out,int& x){out=&x;throw 2;}int main(){int* p;"
         "try{int x=fail(p,x);}catch(int n){return *p;}return 1;}", 3, "outside its lifetime"),
        ("struct C{int n;C(C*& out,C* p):n(42){out=p;throw 0;}};int main(){C* p;"
         "try{C x(p,&x);}catch(int n){return p->n;}return 1;}", 3, "outside its lifetime"),
        ("int main(){int& x=x;return x;}", 2, "self-reference"),
        # In a trivial aggregate, designating a later field is legal. Its lifetime
        # starts only when its own initialization completes.
        ("struct X{int* p;int n;};int main(){X x{&x.n,42};return x.p==&x.n?*x.p:1;}",
         0, "ok 42"),
        ("struct A{int n;};struct X{A* p;A a;};"
         "int main(){X x{&x.a,{42}};return x.p->n;}", 0, "ok 42"),
        ("struct X{int a,b;};int main(){X x{20,++x.a};return x.a+x.b;}", 0, "ok 42"),
        ("struct X{X* p;int n;};int main(){X x=X{&x,42};return x.p==&x?x.p->n:1;}",
         0, "ok 42"),
        ("struct X{X* a[2];int n;};int main(){X x{{&x,&x},42};"
         "return x.a[0]==&x?x.a[1]->n:1;}", 0, "ok 42"),
        ("struct X{int n;};int main(){X x{x.n};return x.n;}",
         3, "outside its lifetime"),
        ("struct X{int a,b;};int main(){X x{x.b,42};return x.a;}",
         3, "outside its lifetime"),
        ("struct X{int a;};int main(){X x{x.a=42};return x.a;}",
         3, "outside its lifetime"),
        ("struct X{int* p;int a,b;};int main(){X x{&x.b,*x.p=42,1};return x.a;}",
         3, "outside its lifetime"),
        ("struct A{int n;};struct X{int b;A a;};"
         "int main(){X x{x.a.n,{1}};return x.b;}", 3, "outside its lifetime"),
        ("struct A{int n;};struct X{int b;A a;};"
         "int main(){X x{x.a.n=1,{1}};return x.b;}", 3, "outside its lifetime"),
        ("struct X{X* p;int n;};int main(){X* out;{X x{&x,42};out=x.p;}return out->n;}",
         3, "outside its lifetime"),
        # Before a non-trivial constructor starts, even taking a member's
        # address or converting to a base is too early ([class.cdtor]).
        ("struct C{int n;C(int*) : n(42){}};int main(){C c(&c.n);return c.n;}",
         3, "outside its lifetime"),
        ("struct C{int n;C(int&) : n(42){}};int main(){C c(c.n);return c.n;}",
         3, "outside its lifetime"),
        ("struct C{int n;C(int x):n(x){}int f(){return 42;}};"
         "int main(){C c(c.f());return c.n;}", 3, "outside its lifetime"),
        ("struct C{int n;C(int x):n(x){}int f(){return 42;}};int call(C* p){return p->f();}"
         "int main(){C c(call(&c));return c.n;}", 3, "outside its lifetime"),
        ("struct B{int n;};struct D:B{D(B*){n=42;}};int main(){D d(&d);return d.n;}",
         3, "outside its lifetime"),
        ("struct B{int n;};struct D:virtual B{D(B*){n=42;}};int main(){D d(&d);return d.n;}",
         3, "outside its lifetime"),
        # D27. Neither a helper nor an already completed first base permits
        # a call on the derived receiver before all its bases have finished.
        ("struct B{B(int){}};struct D:B{int f(){return 0;}D():B(f()){}};int main(){D d;}",
         3, "member call before base initialization"),
        ("struct B{B(int){}};struct D;int call(D*);"
         "struct D:B{int f(){return 0;}D():B(call(this)){}};"
         "int call(D* p){return p->f();}int main(){D d;}",
         3, "member call before base initialization"),
        ("struct A{A(int){}};struct B{B(int){}};"
         "struct D:A,B{int f(){return 0;}D():A(1),B(f()){}};int main(){D d;}",
         3, "member call before base initialization"),
        ("struct B{int f(){return 0;}};struct C{C(int){}};"
         "struct D:B,C{D():C(f()){}};int main(){D d;}",
         3, "member call before base initialization"),
        ("struct B{B(int){}};struct D:B{int n;int f(){return 42;}D():B(0),n(f()){}};"
         "int main(){D d;return d.n;}", 0, "ok 42"),
        # D32. The source's constructor has started. A direct base's address
        # is available before its initializer, but its fields cannot be read.
        ("struct B{int n;B(B* p):n(p==this?42:1){}};"
         "struct D:B{D():B(this){}};int main(){D d;return d.n;}", 0, "ok 42"),
        ("struct B{int n;B(B& p,int v):n(&p==this?v:1){}};"
         "struct D:B{D():B(*this,42){}};int main(){D d;return d.n;}", 0, "ok 42"),
        ("struct B{int n;B(B* p):n(p==this?42:1){}};"
         "struct D:virtual B{D():B(this){}};int main(){D d;return d.n;}", 0, "ok 42"),
        ("struct A{int a;A():a(0){}};struct B{int n;B(B* p):n(p==this?42:1){}};"
         "struct D:A,B{D():A(),B(this){}};int main(){D d;return d.n;}", 0, "ok 42"),
        ("struct B;struct A{B* p;A(B* q):p(q){}};struct B{int n;B():n(42){}};"
         "struct D:A,B{D():A(this),B(){}};int main(){D d;return d.p->n;}", 0, "ok 42"),
        ("struct B{int n;B(int v):n(v){}};int read(B* p){return p->n;}"
         "struct D:B{D():B(read(this)){}};int main(){D d;return d.n;}",
         3, "outside its lifetime"),
        ("struct V{};struct B:V{B(V*){}};struct D:B{D():B(this){}};int main(){D d;}",
         3, "outside its lifetime"),
        # D29. The omitted gap member has already been default-initialized
        # when a is initialized. The later member b is still pending.
        ("struct C{int a,b;C():a(b=42),b(1){}};int main(){C c;return c.a;}",
         3, "outside its lifetime"),
        ("struct C{int a,b[1];C():a(b[0]=42),b{1}{}};int main(){C c;return c.a;}",
         3, "outside its lifetime"),
        ("struct C{int* p;int gap;int a,b;C():p(&b),a(*p=42),b(1){}};"
         "int main(){C c;return c.a;}", 3, "outside its lifetime"),
        ("struct C{int* p;int gap;int a;int b[2];C():p(&b[1]),a(*p=42),b{0,1}{}};"
         "int main(){C c;return c.a;}", 3, "outside its lifetime"),
        ("struct C{int* p;int gap;int a,b;C():p(&b),a(*p=42){}};"
         "int main(){C c;return c.a;}", 3, "outside its lifetime"),
        ("struct C{int* p;int gap;int a;int b[2];C():p(&b[1]),a(*p=42){}};"
         "int main(){C c;return c.a;}", 3, "outside its lifetime"),
        ("struct C{int* p;int gap;int a;int b[2];C():p(&b[1]),a(gap),b{0,1}{}};"
         "int main(){C c;return c.a;}", 3, "indeterminate"),
        ("struct C{int* p;int gap;int a;int b[2];C():p(&b[1]),a(gap=40),b{0,2}{}};"
         "int main(){C c;return c.a+*c.p;}", 0, "ok 42"),
        ("int main(){int a[2][2];a[1][1]=1;return a[0][1];}", 3, "indeterminate"),
        ("int main(){int a[2][2]{};return a[0][2];}", 3, "out-of-bounds"),
        ("int main(){int a[2][2]{};return a[1]-(a[0]+2);}", 3, "across objects"),
        ("int main(){int (*p)[2]=nullptr;{int a[2][2]{};p=a;}return p[1][1];}",
         3, "outside its lifetime"),
        ("int main(){int n=2;auto p=new int[n][2];return p[1][1];}", 3, "indeterminate"),
        ("struct C{int n;};int main(){int n=2;auto p=new C[n][2];return p[1][1].n;}",
         3, "indeterminate"),
        ("int main(){int n=0;auto p=new int[n][2]{};return p[0][0];}", 3, "out-of-bounds"),
        ("int main(){int n=2;auto p=new int[n][2]{};return p[2][0];}", 3, "out-of-bounds"),
        ("int main(){int n=2;auto p=new int[n][2]{};int* q=p[1];delete[] p;return q[0];}",
         3, "outside its lifetime"),
        ("struct C{int n=42;};int main(){int n=2;auto p=new C[n][2];C* q=&p[0][0];"
         "delete[] p;return q->n;}", 3, "outside its lifetime"),
        ("int main(){int n=2;auto p=new int[n][2]{};delete[] (p+1);return 0;}",
         3, "delete of interior pointer"),
        ("int main(){int n=2;auto p=new int[n][2]{};delete[] &p[0][0];return 0;}",
         3, "mismatched or invalid delete"),
        ("int main(){int n=2;auto p=new int[n][2]{};delete[] p;delete[] p;return 0;}",
         3, "outside its lifetime"),
        # O() first zero-initializes the owner. O{} instead aggregate-initializes
        # its elements, whose user-provided constructors leave n indeterminate.
        (aggregate + "int main(){O o=O();return o.r[1].n+42;}", 0, "ok 42"),
        (aggregate + "int main(){O o{};return o.r[1].n;}", 3, "indeterminate"),
        (aggregate + "int main(){O o;return o.r[1].n;}", 3, "indeterminate"),
        (aggregate + "int main(){O* o=new O[2];return o[1].r[1].n;}", 3, "indeterminate"),
        ("struct R{int n;};struct O{R r;O(){}};int main(){O o=O();return o.r.n;}",
         3, "indeterminate"),
        ("struct R{int n;};struct O{R r;O()=default;};int main(){O o{};return o.r.n+42;}",
         0, "ok 42"),
        ("struct R{int n;};struct B{R r;};struct O:B{int k=42;};"
         "int main(){O* p=new O();int n=p->r.n+p->k;delete p;return n;}", 0, "ok 42"),
        ("struct R{int n;R(int x):n(x){}};struct O{R r[2]{{18},{24}};};"
         "int main(){O o=O();return o.r[0].n+o.r[1].n;}", 0, "ok 42"),
        ("struct R{int x;R(){x+=42;}~R(){}};struct O{R r[1]{R()};};"
         "int main(){O o=O();return o.r[0].x;}", 0, "ok 42"),
        ("struct X{int n;};struct R{int n;R(){X local;n=local.n;}};struct O{R r;};"
         "int main(){O o=O();return o.r.n;}", 3, "indeterminate"),
        ("struct R{int x;};int main(){R r{R{42}};return r.x;}", 0, "ok 42"),
        ("struct R{int x;R():x(42){}};int main(){R r{R()};return r.x;}", 2, "CWG 2311"),
        ("struct R{int x;R(){x+=42;}~R(){}};struct O{R r=(0,R());};"
         "int main(){O o=O();return o.r.x;}", 0, "ok 42"),
        ("struct R{int x;R(){++x;}~R(){}};struct O{R r=(R(),R());};"
         "int main(){O o=O();return o.r.x;}", 3, "indeterminate"),
        ("struct R{int x;R(){++x;}~R(){}};struct B{int x;B(const R& r):x(r.x){}};"
         "struct O{B b{R()};};int main(){O o=O();return o.b.x;}", 3, "indeterminate"),
        ("struct S{int a[3]; int tail;}; int main(){S s{{1},7}; return s.a[3];}",
         3, "out-of-bounds"),
        ("struct S{int a[2]; S(){}}; int main(){S s; s.a[0]=1; return s.a[1];}",
         3, "indeterminate"),
        ("struct S{int a[2],b[2];}; int main(){S s{{1},{2}};return s.b-s.a;}",
         3, "pointer subtraction across objects"),
        ("struct S{int a[2];}; int main(){int* p=nullptr;{S s{{1,42}}; p=s.a+1;}return *p;}",
         3, "object outside its lifetime"),
        ("struct S{int a[2];};int main(){S s{{1,41}};"
         "unsigned long t=reinterpret_cast<unsigned long>(s.a+1);"
         "int* p=reinterpret_cast<int*>(t);++*p;return s.a[1];}", 0, "ok 42"),
        ("struct S{int a[3];int tail;};int main(){S s{{1},42};"
         "return s.a+3==&s.tail?s.tail:0;}", 0, "ok 42"),
        ("struct S{int* p[2];};int main(){int n=42;S s{{&n}};"
         "return s.p[1]==nullptr?*s.p[0]:0;}", 0, "ok 42"),
        ("struct S{int a[2];};int main(){const S& s=S{{41,1}};return s.a[0]+s.a[1];}",
         0, "ok 42"),
        ("struct X{int n=21;};struct S{X a[2];};"
         "int main(){S s;return s.a[0].n+s.a[1].n;}", 0, "ok 42"),
        ("struct X{int n=40;};struct S{X a[2];};"
         "int main(){S s{{{2}}};return s.a[0].n+s.a[1].n;}", 0, "ok 42"),
        ("#include <array>\nint main(){int* p=nullptr;{std::array<int,2> arr{1,2};"
         "p=&arr[1];}return *p;}", 3, "object outside its lifetime"),
        ("struct X{~X() noexcept(false){throw 42;}};int main(){int n=0;"
         "try{X x;return 1;}catch(int i){n=i;}return n;}", 0, "ok 42"),
        ("struct X{~X() noexcept(false){throw 42;}};int main(){while(true){"
         "try{X x;break;}catch(int n){return n;}}return 1;}", 0, "ok 42"),
        ("struct X{~X() noexcept(false){throw 42;}};int main(){for(int i=0;i<1;++i){"
         "try{X x;continue;}catch(int n){return n;}}return 1;}", 0, "ok 42"),
        ("int main(){throw 4;}", 5, "no matching handler"),
        ("int main(){throw;}", 5, "rethrow without an active handler"),
        ("void fail() noexcept {throw 2;} int main(){try {fail();} catch(...) {return 3;}}",
         5, "exception escaped a non-throwing function"),
        ("int main(){int* p=nullptr;try{throw 2;}catch(int& x){p=&x;}return *p;}",
         3, "object outside its lifetime"),
        ("struct L{int v;~L(){}};struct O{L l;};int main(){int* p=nullptr;"
         "{O o{{42}};p=&o.l.v;}return *p;}", 3, "object outside its lifetime"),
        ("struct L{int v;~L(){}};int main(){L* a=new L[1]{{42}};"
         "int* p=&a[0].v;delete[] a;return *p;}", 3, "object outside its lifetime"),
        ("struct X{X(){}~X(){}};int main(){X* p=new X[0];delete[] p;return 42;}", 0, "ok 42"),
        ("int main(){int k=0;try{throw 41;}catch(int& x){try{throw;}catch(int& y){++y;}"
         "k=x;}return k;}", 0, "ok 42"),
        ("const int& id(const int& x){return x;} int main(){const int& r=id(42); return r;}",
         3, "object outside its lifetime"),
        ("struct S{int a,b;}; int main(){S s{}; return *(&s.a+1);}", 3, "out-of-bounds"),
        ("struct S{int a,b;}; int main(){S s{}; return &s.b-&s.a;}", 3, "across objects"),
        ("int main(){ for(;;) {} }", 4, "fuel"),
        ("int main(){ return -1234; }", 0, "ok -1234"),
        ("int main(){ return 4294967295u; }", 0, "ok -1"),
        ("int main(){ return (-3 >> 1) + 44; }", 0, "ok 42"),
        ("int main(){ return (1 << 31) == (-2147483647-1); }", 0, "ok 1"),
        ("int main(){ int x=0; return 1 / x; }", 3, "division or remainder by zero"),
        ("int main(){\n    long double d = 0; return 0; }", 2, "probe case.cpp:2:17:"),
        ("int main(){ return nope; }", 2, "Clang rejected input"),
        ("int main(){ int x=0; return x++ + x; }", 2, "unsequenced"),
        ("int main(){ int* p=nullptr; delete p; return !p; }", 0, "ok 1"),
        ("int main(){ int* p=new int; return *p; }", 3, "indeterminate"),
        ("int main(){ int* p=new int[0]; delete[] p; return 6; }", 0, "ok 6"),
        ("int main(){ int x=0; int y=0; return &x+1==&y; }", 0, "ok 0"),
        ("int main(){ int* p=new int[2](); int n=p[1]; delete[] p; return n; }", 0, "ok 0"),
        ("int main(){ int a[3]={1,2}; return (a+3)-a; }", 0, "ok 3"),
        ("int main(){ int a[3]={1,2}; return a[3]; }", 3, "out-of-bounds"),
        ("int f(){ } int main(){return f();}", 3, "control reached end"),
        ("struct S{int x;}; int main(){S* s=new S{1}; delete s; return s->x;}",
         3, "object outside its lifetime"),
        ("struct S{int x;}; int main(){S* s=new S{1}; delete s; delete s;}",
         3, "object outside its lifetime"),
        ("struct S{int x;}; int main(){S s{1}; delete &s;}", 3, "invalid delete"),
        ("int& f(int& a){return a;} int main(){int x=3; f(x)=42; return x;}", 0, "ok 42"),
        ("int main(){ int i=0; int a[3]={i++,i++,i++}; return a[2]*10+a[1]; }", 0, "ok 21"),
        ("int main(){int x=0; do { ++x; if (x<3) continue; }while(x<4); return x;}",
         0, "ok 4"),
    ]
    with tempfile.TemporaryDirectory() as temp:
        path = Path(temp) / "probe case.cpp"
        for source, status, message in samples:
            path.write_text(source)
            try:
                run_case(path, status, message, "--fuel", "2000")
            except AssertionError as exc:
                raise AssertionError(source) from exc
    print(f"CLI passed {len(EXAMPLES)} single-file examples, 1 module example, "
          f"{len(saved)} saved regressions, {extra_checks} trace/fuel checks and {len(samples)} other probes")


if __name__ == "__main__":
    main()
