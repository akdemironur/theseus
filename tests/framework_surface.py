"""Check proof-surface diagnostics, including a forged registration through an opaque helper."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from framework_surface import (APP, PUBLIC, ROOT, SECONDS, TOKEN, ask_graph, audit_fixtures, check,
                               fixture_review, fixture_scripts, fixture_sites, hook_sites, inspect_rule,
                               parse_fixtures, reviewed_fixtures, scan, strip_comments)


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


def fixture_controls():
    source = {}
    fixtures, rules, reviews, tokens = audit_fixtures(source)
    if not reviews:
        return  # Earlier source exports have no mixed fixtures.
    check(reviews.keys() == reviewed_fixtures().keys(), "incomplete fixture inventory")
    table = (Path(__file__).resolve().parents[1] / "verification/SurfaceFixtures.tsv").read_text()
    sample = table.splitlines()[1]
    path, role, sha = sample.split("\t")
    for item in [sample + "\n" + sample, sample.replace(role, "unknown"),
                 sample.replace(path, "tests/framework/../x.lean"), sample.replace(sha, sha[:-1])]:
        reject(lambda: parse_fixtures(table.replace(sample, item)), "invalid fixture review")
    calls = 0
    for path, script in fixture_scripts():
        key = str(path)
        check(TOKEN.findall(script) == [t for t, _, _ in tokens[key]], f"lost tokens in {path}")
        check(PUBLIC.findall(script) == fixtures.get(key, []), f"lost invocation in {path}")
        if key not in reviews:
            check((key in rules) != (key in fixtures), f"misclassified fixture {path}")
            continue
        row = reviews[key]
        decl = row.get("declaration", {})
        calls += len(decl.get("calls", []))
        support = row["support"]
        direct = decl.get("context", {})
        restored = {k: sorted(support.get(k, []) + direct.get(k, [])) for k in support.keys() | direct.keys()}
        check(restored == scan(script), f"lost fixture context in {path}")
    check(calls == 20 and len(reviews) == 138, "reviewed invocation coverage changed")
    prefix = "tests/framework/invoke/"
    for worker, command, line in (("ScopeCombined", "cpp_invoke", 8), ("InstallScopeCombined", "cpp_install", 10)):
        key = prefix + worker + ".lean"
        check(key in fixtures and key not in reviews and tokens[key] == [(command, line, 1)],
              f"unreviewed support or missing worker {worker}")
    gate = reviews[prefix + "AuditScopeCombined.lean"]
    check(gate["role"] == "audit" and gate["support"]["block number"] == [14, 39],
          "combined endpoint checks lost")
    search = prefix + "search/"
    check(reviews[search + "OwnerExpect.lean"]["support"] == {"block number": [9]},
          "missing independent recovery event")
    for file, lines in (("OpenUses", [16, 22]), ("LinkUses", [9, 13])):
        check(tokens[search + file + ".lean"] == [("cpp_client", n, 3) for n in lines],
              f"lost public rule uses in {file}")
    check(reviews[search + "RuleControls.lean"]["support"] == {"machine code": [35, 36]} and
          reviews[search + "SequenceLaws.lean"]["support"] == {"machine code": [10]},
          "missing module exposure checks")
    for kind, line in (("Queue", 9), ("Unique", 11)):
        base = prefix + "isolated/"
        client, link = base + f"Isolated{kind}.lean", base + f"Link{kind}.lean"
        check(client in fixtures and link in fixtures and client not in reviews and link not in reviews
              and tokens[client] == [("cpp_client", 11, 3)] and tokens[link] == [("cpp_install", line, 1)],
              f"missing isolated client or installation for {kind}")
        expected = {"machine code": [14, 15]}
        if kind == "Queue":
            expected["constructor or pattern"] = [23]
        check(reviews[base + f"{kind}InstallAudit.lean"] == {"role": "audit", "support": expected},
              f"lost isolation checks for {kind}")
    for name in ("Count", "Reset"):
        key = f"tests/framework/edits/Binding{name}.lean"
        check(reviews[key]["role"] == "execution" and "executable syntax" in reviews[key]["support"]
              and [t for t, _, _ in tokens[key]] == ["cpp_receipt", "cpp_reopen"],
              f"unaccounted receipt or proof use in {key}")
    check(reviews["tests/framework/pure/Certified.lean"]["declaration"]["context"]["declaration ID"] == [18],
          "manual declaration ID hidden")
    check(reviews["tests/framework/finite-open/OpenClient.lean"]["declaration"]["context"] ==
          {"machine code": [13]}, "machine premise hidden")

    stack = "tests/framework/finite-hidden/"
    engine, control = stack + "HiddenClient.lean", stack + "StackIsolation.lean"
    check(reviews[engine]["role"] == "execution" and
          reviews[engine]["support"]["executable syntax"] == [12] and
          hook_sites("HiddenClient", strip_comments(Path(engine).read_text(), ".lean")) == [91, 93],
          "missing operation pattern or client hooks")
    check(reviews[control]["role"] == "control" and
          reviews[control]["support"]["executable syntax"] == [18, 23] and
          tokens[control] == [("cpp_hidden_client", 29, 7), ("cpp_hidden_client", 43, 3)],
          "lost changed entry or counterfactual client")
    check(tokens[stack + "StackConsumer.lean"] == [("cpp_hidden_client", 14, 3)] and
          fixtures[stack + "StackLibrary.lean"] == ["cpp_verify"],
          "stack consumer or provider missing")
    residual = "tests/framework/plan/returned/ReturnControl.lean"
    check(reviews[residual]["role"] == "diagnostic" and
          reviews[residual]["support"]["coordinates"] == [55, 59] and
          tokens[residual][:2] == [("cpp_operation", 35, 13), ("cpp_operation", 36, 18)],
          "lost return residual or scoped operation changes")

    pair = "tests/framework/derived/owners/Paired"
    for name, expected in (("OpenAB", ["cpp_invoke"]), ("OpenBA", ["cpp_invoke"]),
                           ("Link", ["cpp_install", "cpp_install"])):
        key = pair + name + ".lean"
        check(key in fixtures and key not in reviews and [t for t, _, _ in tokens[key]] == expected,
              "owner invocation embedded in support")
    check(reviews[pair + "Public.lean"]["support"] == {"machine code": [18]},
          "missing scope execution contract")
    check(reviews[pair + "Audit.lean"]["role"] == "audit", "missing owner scope controls")

    boundary = "tests/framework/public-entry/BoundaryControls.lean"
    script = strip_comments(Path(boundary).read_text(), ".lean")
    check(boundary in fixtures and boundary not in reviews and scan(script) == {"constructor or pattern": [8]}
          and tokens[boundary] == [("cpp_client", 21, 59), ("cpp_client", 23, 65)],
          "public entry and support must be distinct")
    count = "tests/framework/algorithms/CountSelection.lean"
    check(count in fixtures and count not in reviews and len(tokens[count]) == 8,
          "unexpected count selector")
    calls = "tests/framework/algorithms/CountExpressions.lean"
    check(calls in reviews and not tokens[calls] and "declaration" not in reviews[calls],
          "lost support when the selector moved")
    check("tests/framework/algorithms/CountResolve.lean" in fixtures, "missing call selector")
    oracle = reviews["tests/framework/algorithms/CountPositions.lean"]
    check(oracle["role"] == "control" and oracle["support"]["coordinates"] == list(range(12, 32)),
          "count source locations hidden")
    check([k for k in sorted(reviews)
           if reviews[k].get("declaration", {}).get("name") == "theorem advance"] ==
          ["tests/framework/pure/Certified.lean", "tests/framework/pure/DispatchIntegral.lean"],
          "conflated declarations across files")

    # Exercise the independent span checks even if a new digest was approved.
    client = Path("tests/framework/views/MixedList.lean")
    text = strip_comments(client.read_text(), ".lean")

    def review(path, script, sha="current"):
        fixture_review(path, script, sha, ("control", "current"), scan(script), fixture_sites(script))

    reject(lambda: review(client, text, "stale"), "review fixture source")
    reject(lambda: review(client, text.replace("theorem client", "theorem wrong")), "stale fixture")
    reject(lambda: review(client, text.replace("cpp_client", "cpp_client <;> cpp_client")), "unindexed")
    reject(lambda: review(client, text.replace("cpp_client", "cpp_client\n  exact Step.one h")), "stale fixture")
    reject(lambda: review(client, text.replace("cpp_client", "cpp_client <;> exact Step.one h")),
           "review declaration")
    reject(lambda: review(client, text + "\nexample : True := by cpp_client"), "unindexed")
    reject(lambda: review(client, text + "\ncpp_invoke Extra"), "unindexed")
    reject(lambda: review(client, text + "\ntheorem client : True := by trivial"), "stale fixture")
    support = Path("tests/framework/Accumulator.lean")
    reject(lambda: review(support, 'def token := "d1"\nexample : True := by cpp_verify'), "unindexed")

    # A copied rule-test basename cannot authorize a different source path.
    from unittest.mock import patch
    pins = reviewed_fixtures()
    with patch("framework_surface.reviewed_fixtures", return_value=pins), \
         patch("framework_surface.digest", return_value=pins[str(client)][1]):
        def one(path, script):
            with patch("framework_surface.fixture_scripts", return_value=[(path, script)]):
                audit_fixtures({})

        reject(lambda: one(Path("tests/framework/new/Cleanup.lean"), text), "requires review")
        reject(lambda: one(Path("tests/framework/Cleanup.lean"), text), "public invocation in rule")
        reject(lambda: one(client, text), "missing fixture reviews")
        with patch("framework_surface.fixture_scripts", return_value=[(client, text)] * 2):
            reject(lambda: audit_fixtures({}), "duplicate fixture path")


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
    fixture_controls()
    registration()
    print("Checked source patterns and rejected an opaque registered predecessor")
