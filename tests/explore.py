"""Black-box checks of the search protocol. Never execute faulting inputs natively."""

from pathlib import Path
import os
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CLI = os.environ.get("THESEUS", ROOT / ".lake/build/bin/theseus")


def main():
    checks = 0

    def run(status, *args):
        nonlocal checks
        result = subprocess.run([CLI, *args], cwd=ROOT, capture_output=True, text=True, timeout=10)
        assert result.returncode == status, (args, result)
        checks += 1
        return result.stdout.splitlines()

    def report(src, expected, *flags, cutoff=None):
        lines = run(6 if cutoff else 0, "--all", *flags, src)
        assert lines[0] == (f"incomplete {cutoff}" if cutoff else "complete"), lines
        assert len(set(lines[1:])) == len(lines) - 1, lines
        assert set(lines[1:]) == {f"ok {n}" for n in expected}, lines

    def query(src, number, evidence, *flags, cutoff=None, ub=None, unsupported=None):
        lines = run(6 if cutoff else 0, "--query", str(number), *flags, src)
        absent = "inconclusive" if cutoff else "excluded"
        assert lines == [
            f"incomplete {cutoff}" if cutoff else "complete",
            f"model normal {number} {evidence}",
            f"model ub {ub or absent}",
            f"model unsupported {unsupported or absent}",
            "C++ coverage unassessed",
        ], lines

    # A reference designator survives a sibling call. Both expressions
    # admit a load after that call, even without a by-value wrapper.
    for suffix in ["", "_id"]:
        report(f"examples/order_load{suffix}.cpp", {1, 2})
    # A reached fault is distinct from a normal result. Never run these
    # sources as native oracles, even on implementations which throw first.
    for side, column in [("left", 16), ("right", 22)]:
        source = f"examples/order_fault_{side}.cpp"
        status, *outcomes = run(0, "--all", source)
        assert status == "complete" and sorted(outcomes) == [
            "ok 42", f"ub {source}:8:{column}: division or remainder by zero"
        ], (status, outcomes)
    report("examples/order_load.cpp", {1}, "--nodes", "100", cutoff="nodes")
    # Each query concerns only the machine model. An observation found
    # before a cutoff remains reachable. Absence then proves nothing.
    delayed = "examples/order_load.cpp"
    query(delayed, 2, "reachable")
    query(delayed, 3, "excluded", "--all")
    assert run(0, "--all", "--query", "+2", delayed) == run(0, "--query", "2", delayed)
    query(delayed, 1, "reachable", "--nodes", "100", cutoff="nodes")
    query(delayed, 2, "inconclusive", "--nodes", "100", cutoff="nodes")
    query(delayed, 1, "inconclusive", "--fuel", "0", cutoff="fuel")
    query("examples/order_fault_left.cpp", 42, "reachable", ub="reachable")
    query("examples/order_fault_left.cpp", 42, "reachable", "--nodes", "70", cutoff="nodes")
    query("examples/order_fault_left.cpp", 42, "reachable", "--nodes", "100",
          cutoff="nodes", ub="reachable")
    query("examples/order_fault_right.cpp", 43, "excluded", ub="reachable")
    query("tests/placement_reference_pending.cpp", 42, "excluded", unsupported="reachable")
    tiny = "examples/return.cpp"
    args = "examples/argument_order.cpp"
    report(args, {1, 10})
    query(args, 1, "reachable", "--arity", "1", cutoff="arity")
    query(args, 10, "inconclusive", "--arity", "0", "--fuel", "10", cutoff="fuel arity")
    for flags in [("--trace", "--query", "1"), ("--query", "1", "--trace"),
                  ("--query", "1", "--query", "1"), ("--query", "1.5"),
                  ("--query", "+-1"), ("--query", "+"),
                  ("--query", "--nodes", "7"), ("--query", "1", "--arity", "8")]:
        run(1, *flags, tiny)
    run(1, "--query")
    nested = "examples/nested_calls.cpp"
    report(nested, {27, 30, 54})
    report(nested, {27, 30, 54}, "--arity", "3")
    report(nested, {27}, "--arity", "2", cutoff="arity")
    report("examples/whole_array_equality.cpp", {0, 1})
    report("examples/replacement.cpp", {42})
    report("examples/class_replacement.cpp", {42})
    report("examples/class_reference.cpp", {42})
    report("examples/class_member_replacement.cpp", {42})
    report("examples/deleted_default.cpp", {42})
    report("tests/class_member_throw.cpp", {42})
    for context, expected in [("local", 1), ("member", 1), ("replacement", 23)]:
        report(f"tests/{context}_temporary_throw.cpp", {expected})
    assert run(0, "--all", "tests/class_member_gap.cpp") == [
        "complete", "ub tests/class_member_gap.cpp:13:20: object outside its lifetime"]
    for name, reason in [("noexcept", "a non-throwing function"), ("terminate", "cleanup during unwinding")]:
        assert run(0, "--all", f"tests/class_member_{name}.cpp") == [
            "complete", f"terminate exception escaped {reason}"]
    report("tests/class_cleanup_caught.cpp", {42})
    report("tests/rollback_before_first.cpp", {0})
    report("tests/rollback_before_last.cpp", {2})
    normal = "examples/nested_rollback.cpp"
    escape = "tests/nested_rollback_escape.cpp"
    # Neither control has an argument-order choice. One transition less
    # cannot certify a missing result, even at the escaping second throw.
    report(normal, {42}, "--fuel", "137", "--arity", "0")
    report(normal, set(), "--fuel", "136", cutoff="fuel")
    assert run(0, "--all", "--fuel", "83", "--arity", "0", escape) == [
        "complete", "terminate exception escaped cleanup during unwinding"]
    query(escape, 42, "inconclusive", "--fuel", "82", cutoff="fuel")
    query(escape, 42, "excluded", "--fuel", "83")
    for case in ["sibling", "object", "rethrow", "bound"]:
        assert run(0, "--all", f"tests/class_cleanup_{case}.cpp") == [
            "complete", "terminate exception escaped cleanup during unwinding"]
    report("examples/class_order.cpp", {34, 65})
    report("examples/tree_order.cpp", {34, 65})
    report("tests/class_copy_order.cpp", {7, 42})
    report("tests/class_reference_nested.cpp", {42})
    assert run(0, "--all", "tests/class_reference_gap.cpp") == [
        "complete", "ub tests/class_reference_gap.cpp:12:16: object outside its lifetime"]
    assert run(0, "--all", "tests/class_reference_pending.cpp") == [
        "complete", "unsupported tests/class_reference_pending.cpp:12:17: invalid class lifetime transition"]
    report("tests/class_destructor_retry.cpp", {42})
    report("tests/class_argument_order.cpp", {12, 21})
    for name, loc in [("class_owed", "6:3"), ("class_owed_unwind", "16:5")]:
        src = f"tests/{name}.cpp"
        assert run(0, "--all", src) == ["complete", f"ub {src}:{loc}: destruction outside its lifetime"]
    report("examples/default_cells.cpp", {42})
    status, outcome = run(0, "--all", "tests/default_neighbor.cpp")
    assert status == "complete" and outcome.startswith("ub ") and "read of indeterminate value" in outcome
    report("examples/placement_default.cpp", {42})
    status, outcome = run(0, "--all", "tests/placement_indeterminate.cpp")
    assert status == "complete" and outcome.startswith("ub ") and "read of indeterminate value" in outcome
    report("examples/placement_retry.cpp", {42})
    report("examples/placement_reference.cpp", {42})
    assert run(0, "--all", "tests/placement_reference_pending.cpp") == [
        "complete", "unsupported tests/placement_reference_pending.cpp:6:19: invalid scalar lifetime transition"]
    report("tests/placement_nested.cpp", {42})
    for name in ["placement_read", "placement_failed", "placement_reference_read"]:
        status, outcome = run(0, "--all", f"tests/{name}.cpp")
        assert status == "complete" and outcome.startswith("ub ") and "outside its lifetime" in outcome
    report("examples/class_exception.cpp", {42})
    report("examples/union.cpp", {42})
    report("tests/union_throw.cpp", {42})
    report("tests/union_cleanup.cpp", {42})
    report("tests/exception_choice.cpp", {1, 2})
    report("tests/exception_return.cpp", {42})
    report("tests/exception_dtor_rethrow.cpp", {42})
    report("examples/selected_lifetime.cpp", {42})
    report("tests/glvalue_base.cpp", {42})
    report("tests/glvalue_call.cpp", {42})
    report("tests/glvalue_comma.cpp", {42})
    report("tests/glvalue_reversed.cpp", {42})
    report("tests/glvalue_zero_offset.cpp", {2})
    report("examples/prvalue_argument.cpp", {42})
    report("tests/prvalue_result.cpp", {42})
    report("tests/prvalue_conditional.cpp", {42})
    report("examples/rollback_reference.cpp", {42})
    report("tests/rollback_order.cpp", {42})
    report("examples/empty_rows.cpp", {42})
    report("examples/heap_prefix.cpp", {42}, "--arity", "0")
    for name in ["array_bound_throw", "array_bound_rethrow", "array_negative", "heap_explicit_default",
                 "heap_omitted_row", "heap_failed_row", "heap_suffix_throw"]:
        report(f"tests/{name}.cpp", {42})
    for name in ["heap_braced_failure", "heap_runtime_failure"]:
        report(f"tests/{name}.cpp", {3})
    report("examples/lifetime_trace.cpp", {42}, "--nodes", "500000", "--fuel", "2000",
           cutoff="nodes")
    report("examples/paren_aggregate.cpp", {42}, "--arity", "0")
    report("examples/paren_array.cpp", {42}, "--arity", "0")
    report("tests/paren_order.cpp", {1}, "--arity", "0")
    report("tests/paren_ctor.cpp", {1, 10})
    report("tests/paren_ctor.cpp", {1}, "--arity", "0", cutoff="arity")
    for name in ["defaults", "failure", "dmi", "value", "nested", "nested_array"]:
        report(f"tests/paren_{name}.cpp", {42}, "--arity", "0")
    assert run(0, "--all", "tests/paren_dangling.cpp") == [
        "complete", "ub tests/paren_dangling.cpp:5:12: object outside its lifetime"]
    report("examples/recursive_lifetime.cpp", {42})
    report("tests/extended_array.cpp", {42})
    report("tests/extended_members.cpp", {42})
    report("tests/extended_order.cpp", {42})
    report("tests/extended_failure.cpp", {42})
    converted = "examples/argument_conversion.cpp"
    report(converted, {3, 6, 7, 19}, "--arity", "4")
    report(converted, {6}, "--arity", "3", cutoff="arity")
    report("tests/converted_reference.cpp", {6, 7, 19})
    report("tests/converted_throw.cpp", {11, 51, 55, 77})
    report(args, {1}, "--arity", "1", cutoff="arity")
    report(args, {1}, "--nodes", "50", cutoff="nodes")
    report(args, set(), "--nodes", "0", cutoff="nodes")
    report(args, set(), "--fuel", "0", cutoff="fuel")
    report(tiny, {42}, "--fuel", "10", "--nodes", "11", "--arity", "0")
    report(tiny, set(), "--fuel", "9", cutoff="fuel")
    report(tiny, set(), "--nodes", "10", cutoff="nodes")
    report("examples/modules/main.cpp", {42}, "--module", "examples/modules/counter.cppm")
    report("examples/publication.cpp", {0, 42})
    for flags in [("--trace", "--all"), ("--allocations", "--all"),
                  ("--query", "1", "--allocations"), ("--nodes", "7"), ("--arity", "1"),
                  ("--all", "--arity", "8"), ("--all", "--nodes", "-1"), ("--all",)]:
        run(1, *flags, *([] if flags == ("--all",) else [tiny]))

    # Coalescing only drops pending states whose complete stacks and stores
    # compare equal at the same depth. Discovery order may differ.
    for path in [args, nested, delayed, converted, "tests/converted_throw.cpp",
                 "examples/order_fault_left.cpp", "examples/order_fault_right.cpp",
                 "examples/publication.cpp", "examples/class_order.cpp",
                 "tests/placement_reference_pending.cpp", "tests/class_copy_order.cpp",
                 "examples/whole_array_equality.cpp", normal, escape]:
        dfs = run(0, "--all", path)
        bfs = run(0, "--all", "--coalesce", path)
        assert bfs[0] == dfs[0] == "complete" and sorted(bfs[1:]) == sorted(dfs[1:])
    query(delayed, 1, "reachable", "--coalesce")
    query(delayed, 3, "excluded", "--coalesce")
    query(nested, 27, "reachable", "--coalesce", "--arity", "2", cutoff="arity")
    query(args, 10, "inconclusive", "--coalesce", "--nodes", "0", cutoff="nodes")
    query(args, 10, "inconclusive", "--coalesce", "--fuel", "0", cutoff="fuel")
    report(tiny, {42}, "--coalesce", "--fuel", "10", "--nodes", "11")
    report(tiny, set(), "--coalesce", "--fuel", "9", cutoff="fuel")
    report(tiny, set(), "--coalesce", "--nodes", "10", cutoff="nodes")
    run(1, "--coalesce", tiny)
    run(1, "--trace", "--coalesce", tiny)

    with tempfile.TemporaryDirectory() as directory:
        src = Path(directory) / "search.cpp"
        src.write_text("int sum(int x,int y){return x+y;}"
                       "int main(){int x=34;int i=0;while(i<8){x=sum(x,1);++i;}return x;}")
        report(src, {42}, "--nodes", "2000", cutoff="nodes")
        report(src, {42}, "--nodes", "2000", "--coalesce")
        src.write_text("int main(){return -1;}")
        query(src, -1, "reachable")
        query(src, 255, "excluded")
        # The left operand of && must finish first. An outside body can
        # still run between that operand and the selected right-hand load.
        src.write_text("int g(int& x){x=1;return 1;} int h(int& x){x=2;return 0;}"
                       "int main(){int x=0;return 10*(g(x) && x==2)+h(x);}")
        report(src, {0, 10})
        # Skipped operands never throw, even under an unsequenced parent.
        for expr, result in [("no() && bad()", 1), ("yes() || bad()", 2),
                             ("yes() && bad()", 42), ("no() || bad()", 42)]:
            src.write_text("int no(){return 0;} int yes(){return 1;} int bad(){throw 1;}"
                           f"int main(){{try{{return ({expr}) + yes();}}catch(int){{return 42;}}}}")
            report(src, {result})
        # Both reads may see the final write. They cannot simultaneously
        # see one another's write, which would require a cycle.
        src.write_text("int& g(int& x){x=1;return x;} int& h(int& x){x=2;return x;}"
                       "int main(){int x=0;return g(x)+10*h(x);}")
        report(src, {11, 21, 22})
        # Two parameters of the same function must be initialized as whole units.
        defs = (ROOT / nested).read_text().split("int main")[0]
        src.write_text(defs + "int pair(int x,int y){return x+y;}"
                       "int main(){int i=0;pair(f(g(i)),h(i));return i;}")
        report(src, {27, 54}, "--arity", "2")
        src.write_text(defs + "int main(){int i=0;(f(g(i)),h(i));return i;}")
        report(src, {27})
        # A throw discards the pending parent and the rest of the schedule.
        src.write_text("int& g(int& i){i=1;return i;} int f(int& i){i=2;return 0;}"
                       "int h(int& i){throw i;}"
                       "int main(){int i=0;try{return f(g(i))+h(i);}catch(int n){return n;}}")
        report(src, {0, 1, 2})
        # A saved value, unlike a returned reference, keeps its snapshot.
        src.write_text("int g(int& i){return ++i;} int f(int x){return x;}"
                       "int h(int& i){i=5;return 0;}"
                       "int main(){int i=0;return f(g(i))+h(i);}")
        report(src, {1, 6})
        # Capturing the argument before or after the sibling changes the result.
        defs = (ROOT / converted).read_text().split("int main")[0]
        body = "int main(){int a[3]={}; int* p=a; int*& r=g(p);"
        result = "return 9*a[0]+3*a[1]+a[2];}"
        src.write_text(defs + body + "int* q=r; h(p); f(q);" + result)
        report(src, {3})
        src.write_text(defs + body + "h(p); int* q=r; f(q);" + result)
        report(src, {7})
        cls = "struct C{int n;C(int a,int b):n(a*10+b){}};"
        src.write_text(cls + "int main(){int i=0;C c(i++,i++);return c.n;}")
        report(src, {1, 10})
        src.write_text(cls + "int main(){int i=0;C c{i++,i++};return c.n;}")
        report(src, {1}, "--arity", "0")
        # Receiver evaluation increments i before either explicit argument.
        src.write_text("struct C{int f(int a,int b){return a*10+b;}};"
                       "C& get(C& c,int& i){++i;return c;}"
                       "int main(){C c;int i=0;return get(c,i).f(i++,i++);}")
        report(src, {12, 21}, "--arity", "2")
        # The left and right calls can throw before the other is entered.
        src.write_text("int f(){throw 1;} int g(){throw 2;}"
                       "int main(){try{return f()+g();}catch(int i){return i;}}")
        report(src, {1, 2})
        src.write_text("int main(){int i=0;return (i++,i++);}")
        report(src, {1})
        src.write_text("int main(){int a=1,b=2;return &a+1!=&b;}")
        report(src, {0, 1})
        src.write_text("int main(){int a[2],b[2];int(&r)[2]=a;return &b!=&r+1;}")
        report(src, {0, 1})
        src.write_text("int main(){int a[2][1],b[1];return &b+1==a;}")
        report(src, {0, 1})
        src.write_text("int main(){int a[2][1],b[1];return &b+1==a+1;}")
        report(src, {0})
        src.write_text("struct S{int a[2];int b[2];};int main(){S x;return &x.a+1==&x.b;}")
        report(src, {1})
        src.write_text("int f(int a,int b){return 42/a;}"
                       "int main(){int i=0;return f(i++,i++);}")
        lines = run(0, "--all", src)
        assert lines[0] == "complete" and len(lines) == 3 and "ok 42" in lines, lines
        assert any(s.startswith("ub ") and "division or remainder by zero" in s for s in lines), lines
        src.write_text("int main(){throw 1;}")
        lines = run(0, "--all", src)
        assert lines[0] == "complete" and lines[1].startswith("terminate "), lines
        src.write_text("int main(){int* p=reinterpret_cast<int*>(1UL);return 42;}")
        lines = run(0, "--all", src)
        assert lines[0] == "complete" and lines[1].startswith("unsupported "), lines
        src.write_text("int f(int x,int y){if(x)return 42; int* p=reinterpret_cast<int*>(1UL);return 0;}"
                       "int main(){int i=0;return f(i++,i++);}")
        query(src, 42, "reachable", unsupported="reachable")
        src.write_text("int main(){return missing;}")
        assert run(2, "--all", src)[0].startswith("unsupported ")
        lines = run(2, "--query", "1", src)
        assert lines[0].startswith("unsupported ") and lines[-1] == "C++ coverage unassessed", lines
        assert not any(line.startswith("model ") for line in lines), lines
        # A truncated result can include several independent cutoff reasons.
        report(args, set(), "--arity", "0", "--fuel", "10", cutoff="fuel arity")
    with tempfile.TemporaryDirectory() as folder:
        src = Path(folder) / "allocation.cpp"

        def trace(status, *args):
            nonlocal checks
            out = subprocess.run([CLI, *args, src], cwd=ROOT, capture_output=True,
                                 text=True, timeout=10)
            assert out.returncode == status and out.stdout == ("fuel\n" if status == 4 else "ok 42\n"), out
            checks += 1
            return out.stderr.splitlines()

        src.write_text("int main(){int* p=new int[0];int* q=new int(42);"
                       "int z=*q;delete[] p;delete q;return z;}")
        events = trace(0, "--allocations")
        array, scalar, released, freed, boundary = events
        assert array.startswith("allocation acquire ") and array.endswith(" array 0"), events
        assert scalar.startswith("allocation acquire ") and scalar.endswith(" single 1"), events
        assert released == array.replace("acquire", "release"), events
        assert freed == scalar.replace("acquire", "release") and boundary == "allocation boundary 0", events
        mixed = trace(0, "--trace", "--allocations")
        assert [e for e in mixed if e.startswith("rule ")] == trace(0, "--trace")
        assert [e for e in mixed if e.startswith("allocation ")] == events
        assert not trace(4, "--allocations", "--fuel", "1")
        # Machine-only control. Reaching final does not release storage.
        src.write_text("int main(){int* p=new int(42);return *p;}")
        allocated, live = trace(0, "--allocations")
        assert allocated.startswith("allocation acquire ") and live == "allocation boundary 1"
    print(f"Exploration passed {checks} CLI checks")


if __name__ == "__main__":
    main()
