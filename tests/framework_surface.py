"""Check proof-surface diagnostics, including a forged registration through an opaque helper."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from framework_surface import (APP, ROOT, SECONDS, ask_graph, check, hook_sites, inspect_rule,
                               scan, strip_comments)


def reject(fn, expected):
    try:
        fn()
    except ValueError as problem:
        check(expected in str(problem), f"wrong failure: {problem}")
        return
    raise AssertionError(f"missing failure: {expected}")


def controls():
    examples = {
        "declaration ID": ['"d123"', '"0xAda"'],
        "coordinates": ['"mod.cpp:24:2"', '"39:14"', 'case «src.h:3:2» =>'],
        "block number": ["addr 2", "Addr.mk (9) 1", "m.blocks[3]?", "⟨2, 0⟩"],
        "executable syntax": ["Expr.lit meta 4", ".ret (some e)", ".block [s]", "body := .decl x"],
        "machine code": [".exec body :: k", ".initLocal i z addr :: k", "Step.one task",
                         ".invoke i key [0] :: k", "def x := m.invoke.field"],
    }
    for role, examples_for_role in examples.items():
        for snippet in examples_for_role:
            code = strip_comments('/- a /- nested comment -/ -/\n' + snippet, ".lean")
            check(scan(code).get(role) == [2], f"missed {role} in {snippet}")
    check(not scan(strip_comments('x.blocks[0]? -- addr 1\n/- "d0" "foo:10:3" -/', ".lean")),
          "erroneous diagnostic")
    imports = ("import tests.framework.invoke.Queue -- open worker\n"
               "public import tests.framework.invoke.InstallQueue\n"
               "import tests.framework.invoke.Instr\n"
               "def run := .invoke i key [0] :: k")
    check(scan(strip_comments(imports, ".lean")) == {"machine code": [3, 4]},
          "module path confused with an instruction or masked a protected name")
    reject(lambda: hook_sites(APP + "Test", "@[tactic Theseus.Framework.cppClient] def f := g"),
           "review procedure hooks")


def registration():
    # Reuse the actual compiler, registry and dependency walker. Keep the
    # temporary module in the Theseus package without modifying the build.
    with TemporaryDirectory() as temporary:
        root = Path(temporary)
        package = root / "Theseus"
        package.mkdir()
        src = package / "RegistrationProbe.lean"
        src.write_text("""import Theseus.Framework.Automatic.Mode
import Theseus.Logic.Bump
open Theseus.Logic

private opaque hidden : Bump reference := reference_bump
@[cpp_operation] theorem forwarded : Bump reference := hidden
@[cpp_operation] theorem unrelated : True := True.intro
""")
        for item in Path(".lake/build/lib/lean/Theseus").resolve().iterdir():
            check(not item.name.startswith("RegistrationProbe."), "probe name collision")
            (package / item.name).symlink_to(item)
        env = dict(os.environ, LEAN_PATH=str(root))
        subprocess.run(["lake", "env", "lean", "-j1", "-R", root, "-o", src.with_suffix(".olean"), src],
                       env=env, check=True, timeout=SECONDS)
        graph, _, registry = ask_graph(["Theseus.RegistrationProbe"], root)
        check({"forwarded", "unrelated"} <= set(registry["cpp_operation"]), "missing active rules")
        old = "Theseus.Logic.reference_bump"
        inspect_rule(graph, "unrelated", {old})
        reject(lambda: inspect_rule(graph, "forwarded", {old}),
               f"registration forwarded depends on forbidden proof ['{old}']")


if __name__ == "__main__":
    os.chdir(ROOT)
    controls()
    registration()
    print("Checked source patterns and rejected an opaque registered predecessor")
