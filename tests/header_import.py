"""Positive native importer and CLI checks before isolated header controls."""
from hashlib import sha256
import os
from pathlib import Path
from shutil import which
import subprocess
import tempfile

CLI = os.environ.get("THESEUS", ".lake/build/bin/theseus")
CLI = which(CLI) or CLI


def without_python(tmp):
    toolchain = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
    tools = tmp / "bin"
    tools.mkdir()
    for tool in ["git", "sha256sum", "clang++", *[f"clang++-{n}" for n in range(23, 15, -1)]]:
        if path := which(tool):
            (tools / tool).symlink_to(path)
    env = dict(os.environ, PATH=f"{toolchain}/bin{os.pathsep}{tools}")
    if driver := env.get("CLANGXX"):
        env["CLANGXX"] = which(driver) or driver
    assert not any(which(name, path=env["PATH"]) for name in ("python", "python3"))
    return env


def run(*args, status=0, diagnostic="", stdout=None):
    result = subprocess.run([CLI, *args], text=True, capture_output=True, env=env)
    if (result.returncode != status or diagnostic not in result.stderr or
            (stdout is not None and result.stdout.strip() != stdout)):
        raise AssertionError(f"Expected {status=} {diagnostic=} {stdout=}, got {result}")


def check(cmd, reject=""):
    dst = cmd[2]
    before = dst.read_bytes() if dst.exists() else None
    run(*cmd, status=1 if reject else 0, diagnostic=reject)
    assert before == (dst.read_bytes() if dst.exists() else None), cmd


with tempfile.TemporaryDirectory() as dirname:
    tmp = Path(dirname)
    env = without_python(tmp)
    include = tmp / "include"
    sub = include / "math"
    sub.mkdir(parents=True)
    leaf = sub / "leaf.hpp"
    header = sub / "policy.hpp"
    source = tmp / "client.cpp"
    leaf.write_text("""inline int increment(int x) { return x + 1; }
inline int increment(bool x) { return x ? 3 : 4; }
""")
    header.write_text("""#include "leaf.hpp"
#ifndef ARG
#define ARG int
#endif
#ifndef ADD
#define ADD 1
#endif
struct Policy {
    int n;
    int adjust(ARG x) const { return increment(x) + n + ADD; }
};
""")
    body = """#include <math/policy.hpp>
int main() { Policy p{1}; return p.adjust(39); }
"""
    source.write_text(body)
    library = ["import", header, tmp / "Library.lean", "--name", "Demo.lib",
               "--library", "--include", include]
    client = ["import", source, tmp / "Client.lean", "--name", "Demo.client",
              "--link", header, "--include", include]
    for cmd in [library, client]:
        run(*cmd, "--write")
        check(cmd)
        code = cmd[2].read_text()
        assert str(tmp) not in code and "0x" not in code
        for file in ([header, leaf] if cmd == library else [source, header, leaf]):
            assert sha256(file.read_bytes()).hexdigest() in code
        assert "_Z9incrementb" in code and "_Z9incrementi" in code
    run("--all", "--link", header, "--include", include, source, stdout="complete\nok 42")

    # One previously unseen local appears before all header declarations.
    # Header declaration IDs must remain identical after normalization.
    source.write_text("int unrelated(int x) { return x; }\n" + body)
    check(client, "stale translation")
    run(*client, "--write")
    check(client)
    check(library)
    code = "import Theseus.Header\n" + "\n".join(
        cmd[2].read_text().removeprefix("import Theseus.Syntax\n") for cmd in [library, client])
    # The newly introduced caller function is absent from the header.
    # The wrong overload changes the result of the function lookup.
    proof = """
open Theseus
theorem linked : Header.Linked Demo.lib Demo.client := by
  constructor <;> first | rfl | decide

example : Demo.client.funcs.find? (·.name == "_Z9incrementi") = some Demo.lib.funcs[0]! :=
  linked.function rfl
example : Demo.client.records.find? (·.name == "Policy") = some Demo.lib.records[0]! :=
  linked.record rfl
example : Demo.lib.constantFns.contains "_Z9incrementi" =
    Demo.client.constantFns.contains "_Z9incrementi" :=
  linked.constant (fn := Demo.lib.funcs[0]!) rfl
example : Demo.client.funcs.find? (·.name == "_Z9incrementb") ≠ some Demo.lib.funcs[0]! := by
  intro h
  have bad := List.find?_some h
  exact Bool.noConfusion (show false = true from bad)
"""
    subprocess.run(["lake", "env", "lean", "--stdin"], text=True, check=True,
                   env=env, input=code + proof)

    # Change just the call target, even though the replacement also exists.
    fresh = client[2].read_text()
    start = fresh.rindex('"_Z9incrementi"')
    client[2].write_text(fresh[:start] + fresh[start:].replace('"_Z9incrementi"', '"_Z9incrementb"'))
    check(client, "stale translation")
    client[2].write_text(fresh)
    check(client)

    for dep in [leaf, header]:
        saved = dep.read_bytes()
        dep.write_bytes(saved + b"// edit without changing the term\n")
        check(library, "stale translation")
        check(client, "stale translation")
        dep.write_bytes(saved)
        check(client)
    check([*client, "--include", sub], "stale translation")
    check([*client[:6], leaf, *client[7:]], "different header dependencies")
    check(["import", leaf, library[2], "--name", "Demo.lib"], "missing definition of main")
    source.write_text("#define ADD 2\n" + body)
    check(client, "Conflicting header definition")
    source.write_text("#define ARG bool\n" + body)
    check(client, "Incompatible header declarations")
    source.write_text("#include <math/policy.hpp>\n")
    check(client, "Missing definition of main in client")
    source.write_text("int main() { return 42; }\n")
    check(client, "did not include")
    check(["import", source, client[2], "--name", "Demo.client", "--library"], "cannot define main")
    leaf.write_text("int increment(int x);\n")
    check(library, "no definition of 'increment'")

    # Distinct named namespaces can export records and free functions
    # with exactly the same spelling and parameter types.
    header.write_text("""namespace first {
struct Cell {
    int n;
    Cell(int x) : n(x) {}
    int read() const { return n; }
};
inline int add(int x) { return x + 1; }
}
namespace second {
struct Cell {
    int n;
    Cell(int x) : n(x) {}
    int read() const { return n; }
};
inline int add(int x) { return x + 3; }
}
namespace demo { using first::Cell; }
""")
    source.write_text("""#include <math/policy.hpp>
int main() {
    demo::Cell x(21);
    second::Cell y(17);
    return first::add(x.read()) + second::add(y.read());
}
""")
    for cmd in [library, client]:
        run(*cmd, "--write")
        check(cmd)
        text = cmd[2].read_text()
        assert all(qualified in text for qualified in ["first::Cell", "second::Cell"])
    run("--link", header, "--include", include, source, stdout="ok 42")
    original = header.read_text()
    header.write_text(original.replace("namespace first", "namespace", 1)
                      .replace("namespace demo { using first::Cell; }", ""))
    check(library, "anonymous namespace")
    header.write_text(original + "struct Cell;\n")
    check(library, "incomplete record")

    # One compiler-selected implementation per concrete instantiation.
    header.write_bytes(Path("tests/header/fixed.hpp").read_bytes())
    fixed = Path("tests/header/fixed.cpp").read_text().replace('"fixed.hpp"', '<math/policy.hpp>')
    source.write_text(fixed)
    for cmd in [library, client]:
        run(*cmd, "--write")
        check(cmd)
    run("--all", "--link", header, "--include", include, source, stdout="complete\nok 42")
    code = "import Theseus.Header\n" + "\n".join(
        cmd[2].read_text().removeprefix("import Theseus.Syntax\n") for cmd in [library, client])
    proof = """
open Theseus
theorem linked : Header.Linked Demo.lib Demo.client := by
  constructor <;> first | rfl | decide
example : Demo.lib.records.map Record.name =
    ["tables::Fixed<int, 2>", "tables::Fixed<int, 3>", "tables::Fixed<bool, 2>"] := rfl
example : Demo.client.funcs.find? (·.name == "_ZNK6tables5FixedIiLj3EE2atIiEEiT_") =
    some Demo.lib.funcs[3]! := linked.function rfl
"""
    subprocess.run(["lake", "env", "lean", "--stdin"], text=True, check=True,
                   env=env, input=code + proof)
    source.write_text(fixed.replace("int, 3", "int, 4"))
    check(client, "Incompatible header declarations")
    source.write_text(fixed.replace("b.at(1)", "b.at(1u)"))
    check(client, "Incompatible header declarations")

    # Real instantiation source, independent of both callers. Check one
    # shared library again after importing a disjoint subset of its methods.
    header.write_text("""#ifndef SCALE
#define SCALE 1
#endif
namespace api {
template<class T, unsigned N>
struct Table {
    T data[N];
    T at(unsigned i) const { return data[i] * SCALE; }
    unsigned size() const { return N; }
};
}
""")
    selector = tmp / "api.cpp"
    selector.write_text("""#include <math/policy.hpp>
int select_operations() {
    api::Table<int, 2> x{{37, 5}};
    api::Table<int, 3> y{{1, 2, 3}};
    return x.at(0) + y.size();
}
""")
    library += ["--instantiate", selector]
    client += ["--instantiate", selector]
    run(*library, "--write")
    check(library)
    assert "select_operations" not in library[2].read_text()
    assert sha256(selector.read_bytes()).hexdigest() in library[2].read_text()
    for body in ["""api::Table<int, 2> x{{37, 5}};
    return x.at(0) + x.data[1];""",
                 """api::Table<int, 3> y{{12, 18, 39}};
    return y.size() + y.data[2];"""]:
        source.write_text(f"""#include <math/policy.hpp>
int main() {{
    {body}
}}
""")
        run(*client, "--write")
        check(client)
        check(library)
        run("--all", "--link", header, "--include", include, "--instantiate", selector,
            source, stdout="complete\nok 42")
        code = "import Theseus.Header\n" + "\n".join(
            cmd[2].read_text().removeprefix("import Theseus.Syntax\n") for cmd in [library, client])
        subprocess.run(["lake", "env", "lean", "--stdin"], text=True, check=True, env=env,
                       input=code + """
theorem linked : Theseus.Header.Linked Demo.lib Demo.client := by
  constructor <;> first | rfl | decide
""")
    selector_body = selector.read_text()
    selector.write_text(selector_body + "// selector edit\n")
    check(library, "stale translation")
    check(client, "stale translation")
    selector.write_text(selector_body)
    check(client)
    text = source.read_text()
    source.write_text(text.replace("y.size()", "y.at(2)"))
    check(client, "specialization absent")
    source.write_text("#define SCALE 2\n" + text)
    check(client, "Incompatible preprocessed header")
    source.write_text(text)
    check(client)
    check([*client[:-1], source], "Expected separate instantiation source")

    # Empty standard base with an unnamed parameter. The full system
    # dependency list must be captured without absolute build paths.
    library = library[:-2]
    client = client[:-2]
    tag = Path("tests/header/tags.hpp").read_text()
    header.write_text(tag)
    source.write_text(Path("tests/header/tags.cpp").read_text().replace('"tags.hpp"',
                                                                         '<math/policy.hpp>'))
    for cmd in [library, client]:
        run(*cmd, "--write")
        check(cmd)
        generated = cmd[2].read_text()
        assert "-- @system/0/type_traits SHA256 " in generated
        assert "std::integral_constant<bool, false>" in generated
        assert "/usr/" not in generated
    run("--all", "--link", header, "--include", include, source, stdout="complete\nok 42")
    header.write_text(tag.replace("std::false_type)", "std::false_type t)"))
    check(library, "record parameter by value")
    header.write_text(tag + "inline bool read() { return std::true_type::value; }\n")
    check(library, "unmodeled external variable")
    header.write_text("#include <iostream>\n" + tag)
    check(library, "Unmodeled system header")

    operators = Path("tests/header/operators.hpp").read_text()
    calls = Path("tests/header/operators.cpp").read_text().replace('"operators.hpp"',
                                                                   '<math/policy.hpp>')
    header.write_text(operators)
    source.write_text(calls)
    for cmd in [library, client]:
        run(*cmd, "--write")
        check(cmd)
        generated = cmd[2].read_text()
        assert "_Z4takeOi" in generated and "_Z4moveRi" in generated
        assert "_ZNK4ReadclERi" in generated and "_ZN6CursorppEv" in generated
    run("--all", "--link", header, "--include", include, source, stdout="complete\nok 42")
    source.write_text(calls.replace("if (a != b)", "if (++a != b)"))
    check(client, "comparison requires a fixed receiver")
    header.write_text(operators.replace("operator++()", "operator++(int)"))
    check(library, "unsupported class function")

    aliases = Path("tests/header/aliases.hpp").read_text()
    header.write_text(aliases)
    source.write_text(Path("tests/header/aliases.cpp").read_text().replace('"aliases.hpp"',
                                                                            '<math/policy.hpp>'))
    for cmd in [library, client]:
        run(*cmd, "--write")
        check(cmd)
        generated = cmd[2].read_text()
        assert "view::Cell<int, false>" in generated
        assert "view::Cell<unsigned int, false>" in generated
    run("--all", "--link", header, "--include", include, source, stdout="complete\nok 42")
    header.write_text(aliases.replace("return *p;", "using target = bool; return *p;"))
    check(library, "local declaration shadows a class alias")
    header.write_text("struct target {};\n" + aliases)
    check(library, "class alias shadows a global record")

    assertion = Path("tests/header/assertion.hpp").read_text()
    header.write_text(assertion)
    calls = Path("tests/header/assertion.cpp").read_text().replace('"assertion.hpp"',
                                                                   '<math/policy.hpp>')
    source.write_text(calls)
    for cmd in [library, client]:
        run(*cmd, "--write")
        check(cmd)
        assert "builtin:assert:abort" in cmd[2].read_text()
    link = ["--link", header, "--include", include, source]
    run("--all", *link, stdout="complete\nok 42")
    source.write_text(calls.replace("check_value(41)", "check_value(0)"))
    fail = "abort @library/policy.hpp:4:5: assertion failed"
    run(*link, status=7, stdout=fail)
    run("--all", *link, stdout=f"complete\n{fail}")
    run("--query", "42", *link, stdout="""complete
model normal 42 excluded
model ub excluded
model unsupported excluded
model assertion reachable
C++ coverage unassessed""")
    header.write_text(assertion + 'inline void bad() { __assert_fail("x", "file", 1, "fn"); }\n')
    check(library, "expected a direct call")

    overlap = Path("tests/header/overlap.hpp").read_text()
    clang = env.get("CLANGXX") or next(
        name for name in ["clang++", *[f"clang++-{n}" for n in range(23, 15, -1)]]
        if which(name, path=env["PATH"]))
    layout = subprocess.check_output(
        [clang, "-std=c++20", "--target=x86_64-pc-linux-gnu", "-fsyntax-only", "-Xclang",
         "-fdump-record-layouts", "tests/header/overlap.cpp"], text=True, env=env)
    expected = ("0 | struct Counter 0 | int value 0 | struct Add operation (empty) "
                "| [sizeof=4, dsize=4, align=4,")
    assert expected in " ".join(layout.split())
    header.write_text(overlap)
    calls = Path("tests/header/overlap.cpp").read_text().replace('"overlap.hpp"',
                                                                 '<math/policy.hpp>')
    source.write_text(calls)
    for cmd in [library, client]:
        run(*cmd, "--write")
        check(cmd)
        assert "overlap:Counter/operation" in cmd[2].read_text()
    run("--all", *link, stdout="complete\nok 42")
    code = "import Theseus.Memory\n" + library[2].read_text()
    proof = """
open Theseus
set_option maxRecDepth 4096
def checkedShape : Option (Nat × Nat × List (Nat × Nat)) := do
  let r ← Demo.lib.records.find? (·.name == "Counter")
  let l ← (Memory.layout Demo.lib.records (Demo.lib.records.length + 1) r.fields).toOption
  return (l.size, l.alignment, l.slots)

def reserved : Option (Nat × Nat × Option (Nat × Nat)) := do
  let r ← Demo.lib.records.find? (·.name == "Counter")
  let (m, x) ← (({} : Memory).record r.fields (some (.record r.name)) Demo.lib.records).toOption
  let .loc a ← (m.member x "field:Counter/value").toOption | none
  let .loc b ← (m.member x "overlap:Counter/operation").toOption | none
  return (a.block, b.block, m.relative a b)

example : checkedShape = some (4, 4, [(0, 4), (0, 0)]) := by decide +kernel
example : reserved = some (2, 3, some (0, 0)) := by decide +kernel
"""
    subprocess.run(["lake", "env", "lean", "--stdin"], text=True, check=True,
                   env=env, input=code + proof)
    source.write_text(calls.replace("return c.read();",
                                    "return reinterpret_cast<unsigned long>(&c.operation) == 0;"))
    check(client, "integer pointer token in program with overlapping members")
    header.write_text(overlap.replace("struct Add {", "struct Add { int data;"))
    check(library, "expected one trailing trivial empty class member")
    header.write_text(overlap.replace("std::move(op)) {}", "std::move(op)) { op(n); }"))
    check(library, "parameter attributes or default argument")
    assignment = Path("tests/header/assignment.hpp").read_text()
    header.write_text(assignment)
    calls = Path("tests/header/assignment.cpp").read_text().replace('"assignment.hpp"',
                                                                    '<math/policy.hpp>')
    source.write_text(calls)
    for cmd in [library, client]:
        run(*cmd, "--write")
        check(cmd)
        assert "_ZN5ValueaSEOS_" in cmd[2].read_text()
    run("--all", *link, stdout="complete\nok 42")
    for change in [calls.replace("b =", "pick(b) ="), calls.replace(">(a)", ">(pick(a))")]:
        source.write_text(change)
        check(client, "move assignment requires fixed objects")

    pointers = calls.replace("    b = static_cast<Value &&>(a);", """    Value *dst = &b;
    Value *src = &a;
    if (&(*dst = static_cast<Value &&>(*src)) != dst) return 1;""").replace(
        "b = static_cast<Value &&>(b);", "*dst = static_cast<Value &&>(*dst);")
    source.write_text(pointers)
    run(*client, "--write")
    check(client)
    run("--all", *link, stdout="complete\nok 42")
    # Isolate the operand check from the outer comparison and subsequent
    # self-assignment. A post-increment here can form a one-past pointer.
    for lhs, rhs in [("*dst++", "*src"), ("*dst", "*src++"),
                     ("pick(*dst)", "*src"), ("*dst", "pick(*src)")]:
        source.write_text(pointers.split("    if (&(")[0] +
                          f"    {lhs} = static_cast<Value &&>({rhs});\n    return 0;\n}}\n")
        check(client, "move assignment requires fixed objects")

    result = Path("tests/header/result.hpp").read_text()
    header.write_text(result)
    calls = Path("tests/header/result.cpp").read_text().replace('"result.hpp"',
                                                                '<math/policy.hpp>')
    source.write_text(calls)
    for cmd in [library, client]:
        run(*cmd, "--write")
        check(cmd)
        generated = cmd[2].read_text()
        assert "_ZN4Pair5firstEv" in generated and "_ZN4Pair6secondEv" in generated
    run("--all", *link, stdout="complete\nok 42")
    for change in [result.replace("return Item(data, 0);", "int i = 0; return Item(data, i);"),
                   result.replace("offset(index) {}", "offset(index) { (void)this; }"),
                   result.replace("int *p;", "int *p; ~Item() {}")]:
        header.write_text(change)
        check(library, "record return by value")

    traits = Path("tests/header/traits.hpp").read_text()
    header.write_text(traits)
    calls = Path("tests/header/traits.cpp").read_text().replace('"traits.hpp"',
                                                                '<math/policy.hpp>')
    source.write_text(calls)
    for cmd in [library, client]:
        run(*cmd, "--write")
        check(cmd)
        generated = cmd[2].read_text()
        assert generated.count("nonThrowing := true") == 2
    run("--all", *link, stdout="complete\nok 42")
    header.write_text(traits.replace("std::is_nothrow_move_assignable<int>::value",
                                     "std::is_trivial<int>::value"))
    check(library, "computed exception specification")
    header.write_text(traits.replace("struct Slot", """namespace own {
namespace std = ::std;
struct Slot""") + "}\n")
    check(library, "user declaration of std in a system-header unit")
print("Header imports, transitive freshness, checked renaming, linkage and controls passed")
