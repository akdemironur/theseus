"""Exercise the public lower_bound quickstart, repair and acceptance controls.

Run with python3 tests/terminal/workflow.py /absolute/path/to/sdk/bin/theseus.
Only the installed search.cpp and CMakeLists.txt are copied into the application.
"""
from contextlib import contextmanager
import json
import os
from pathlib import Path
import select
import shutil
import subprocess
import sys
import tempfile
import time


def replace_once(text, old, new):
    assert text.count(old) == 1, old
    return text.replace(old, new)


def exercise(exe):
    root = Path(tempfile.mkdtemp(prefix="theseus-workflow-"))
    app = root / "app"
    app.mkdir()
    print(f"Application and reports in {root}", flush=True)
    tool = exe.resolve(strict=True)
    env = dict(os.environ)
    env.pop("LEAN_PATH", None)
    env["PATH"] = f"{tool.parent}{os.pathsep}{env['PATH']}"
    calls = []

    def report(request, text, start, expected, code=None):
        data = json.loads(text)
        calls.append(dict(request=request, status=data["status"], exit=code,
                          elapsed_ms=round(1000 * (time.monotonic() - start)),
                          kernel_ms=data.get("kernel_ms"), barrier_ms=data.get("barrier_ms")))
        print(calls[-1], flush=True)
        (root / "steps.json").write_text(json.dumps(calls, indent=2))
        (root / f"response-{len(calls)}.json").write_text(text)
        assert data["schema"] == "theseus.project/v1"
        assert data["status"] == expected, str(data)[:1800]
        return data

    def cli(*args, expect, exit_code=0):
        start = time.monotonic()
        out = subprocess.run([tool, *args, "--json"], cwd=app, text=True,
                             env=env, capture_output=True, timeout=360)
        assert out.stdout, out.stderr
        data = report(args, out.stdout, start, expect, out.returncode)
        assert out.returncode == exit_code, out.stderr
        return data

    @contextmanager
    def session():
        with subprocess.Popen([tool, "session"], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                              cwd=app, text=True, env=env) as worker:
            def send(op, expect, **params):
                line = json.dumps(dict(op=op, **params)) if op else "{"
                start = time.monotonic()
                worker.stdin.write(line + "\n")
                worker.stdin.flush()
                assert select.select([worker.stdout], [], [], 300)[0], "session stalled"
                return report(line, worker.stdout.readline(), start, expect)

            try:
                yield send
                send("close", "closed")
                assert worker.wait(timeout=30) == 0
            finally:
                if worker.poll() is None:
                    worker.terminate()

    # Quickstart. The domain and reference model are the two definitions
    # the guide asks the author to supply. Retain the generated layout.
    doctor = cli("doctor", expect="ready")
    cli("--json", "verfiy", expect="invalid_input", exit_code=1)
    cli("verfiy", expect="invalid_input", exit_code=1)
    cli("verify", "--target", "a", "--target", "b", expect="invalid_input", exit_code=1)
    cli("check", "--changed", "--fresh", expect="invalid_input", exit_code=1)
    assert doctor["installed"] and Path(doctor["root"]) == tool.parent.parent
    for name in ("CMakeLists.txt", "search.cpp"):
        shutil.copy(tool.parent.parent / "examples/terminal/search" / name, app)
    subprocess.run(["cmake", "-S", ".", "-B", "build", "-G", "Ninja",
                    "-DCMAKE_CXX_COMPILER=clang++-22", "-DCMAKE_EXPORT_COMPILE_COMMANDS=ON"],
                   cwd=app, env=env, check=True)
    subprocess.run(["cmake", "--build", "build"], cwd=app, env=env, check=True)

    entry = cli("init", expect="initialized")["entry"]
    assert Path(entry["database"]) == app / "build/compile_commands.json"
    catalog = cli("inspect", expect="candidates")
    assert {d["qualified"] for d in catalog["candidates"]} == {"lower_bound", "count_equal"}
    selected = cli("inspect", "--function", "lower_bound(int const*, int, int)",
                   "--target", "search", expect="selected")
    assert selected["entry"] == entry and selected["result"] == "int"
    assert [p["name"] for p in selected["parameters"]] == ["data", "size", "key"]
    created = cli("generate", expect="generated")
    assert created["translation"] == selected["translation"]
    folder = app / "verification/search"
    source = app / "search.cpp"
    spec = folder / "Spec.lean"
    proof = folder / "Proof.lean"
    imported = folder / "Imported.lean"
    lock = folder / "contract.lock.json"
    draft = cli("check", expect="open", exit_code=2)
    assert "Contract" in draft["goals"][0]["target"]
    cli("lock", expect="draft", exit_code=1)
    assert not lock.exists()
    proposed = spec.read_text()
    spec.write_text(proposed.replace("THESEUS_DRAFT", "") + "\ndef other := 7\n")
    cli("lock", expect="draft", exit_code=1)
    for predicate, reason in [("True", "ignores the program argument"),
                              ("_p = _p", "Bind the contract to App.symbol")]:
        spec.write_text(f"import Imported\ndef App.Claim (_p : Theseus.Program) := {predicate}\n")
        invalid = cli("lock", expect="lean_error", exit_code=1)
        assert reason in str(invalid["diagnostics"]), invalid
        assert not lock.exists()
    spec.write_text(proposed)

    original = source.read_text()
    claim = "".join(s for s in spec.read_text().splitlines(keepends=True) if not s.startswith("--"))
    claim = replace_once(claim, "xs.length ≤ 2147483647",
                         "xs.length ≤ 2147483647 ∧ xs.Pairwise (· ≤ ·)")
    claim = replace_once(claim, "def objective (_ : List Int) (_ : Int) : Nat := 0",
                         "def objective (xs : List Int) (key : Int) : Nat := xs.findIdx (fun x => decide (key ≤ x))")
    spec.write_text(claim)
    starter = proof.read_text().split("theorem result")[0] + """cpp_readonly_prove selected

theorem result : Claim program := by
  cpp_inspect

end App
"""
    proof.write_text(starter)
    assert cli("generate", expect="generated")["created"] == []
    assert spec.read_text() == claim and proof.read_text() == starter
    first = cli("lock", expect="locked")
    goals = cli("goals", expect="open", exit_code=2)
    goal, = goals["goals"]
    assert goal["expanded"] == "App.Claim App.program"
    assert cli("explain", goal["id"], expect="context")["goal"] == goal
    hints = cli("suggest", goal["id"], expect="suggestions")
    assert any(law["name"] == "App.correct" for law in hints["typeMatches"])
    assert "objective" in goals["proposals"][0]["candidate"]
    assert "partitionAt" in goals["proposals"][0]["script"]

    with session() as send:
        before = send("state", "open")
        assert before["snapshot"] == goals["snapshot"] and before["goals"][0]["id"] == goal["id"]
        brief = send("state", "open", compact=True)
        assert brief["goals"][0]["id"] == goal["id"] and "locals" not in brief["goals"][0]
        send("state", "invalid_input", schema="theseus.project/v2")
        send("try", "invalid_input", tactic="intro c", goal=17)
        send("inspect", "invalid_input", line="7")
        send("suggest", "invalid_input", laws="correct")
        send("replay", "invalid_input", **{"from": False})
        send("close", "invalid_input", compact="false")
        send("abandon", "invalid_input")
        send("ask", "unsupported", question="(by trivial)")
        send("why", "missing_goal", goal="missing")
        proposals = send("suggest", "suggestions", laws=["correct", "NoSuchLaw"])
        assert proposals["alternatives"][0]["accepted"] and not proposals["alternatives"][1]["accepted"]
        assert any(x["name"] == "App.correct" for x in proposals["typeMatches"])
        failed = send("try", "failed_attempt", tactic="assumption")
        assert {"schema": before["schema"], **failed["unchanged"]} == before and failed["failure"]
        partial = send("try", "open", tactic="intro c")
        assert any(x["name"] == "c" for x in partial["goals"][0]["locals"])
        closing = send("try", "checked", tactic="exact correct")
        send("replay", "invalid_input", **{"from": closing["fork"]})
        assert closing["steps"][0]["stepHeartbeats"] > 0
        assert closing["steps"][0]["dependencies"] == ["App.correct"]
        assert not closing["goals"] and "exact correct" in closing["patch"]
        assert proof.read_text() == starter
        accepted = send("commit", "checked", **{"from": closing["fork"]})
        assert accepted["edit"] == "committed"
    solved = proof.read_text()
    assert "exact correct" in solved and "intro c" not in solved
    cli("check", "--changed", expect="checked")
    cache = app / ".theseus/cache/search/Proof"
    (cache / "last.olean").write_bytes(b"broken feedback object")
    assert cli("check", "--changed", expect="checked")["profile"][-1]["reason"] == "invalid_object"
    (cache / "last.json").write_text("{")
    assert cli("check", "--changed", expect="checked")["profile"][-1]["reason"] == "invalid_receipt"
    assert cli("check", "--changed", expect="checked")["profile"][-1]["reason"] == "unchanged"

    def verify(op, agreement):
        result = cli(op, "--target", "search", expect="verified")
        assert result["theorem"] == "App.result : App.Claim App.program"
        assert result["lock"] == agreement["lock"]
        assert result["translation"] == agreement["translation"]
        assert result["replayed"] == ["Imported", "Spec", "Proof", "TerminalAudit"]
        assert all(row["action"] == "elaborated" for row in result["profile"])
        assert result["kernel_ms"] > 0
        return result

    verify("verify", first)
    verify("replay", first)

    # Restart. A malformed request, abandoned branch, external edit and
    # cancellation must never commit a trial or conceal the new disk state.
    proof.write_text(starter)
    with session() as send:
        assert send("state", "open")["snapshot"] == goals["snapshot"]
        send(None, "invalid_input")
        branch = send("try", "open", tactic="intro c")
        child = send("step", "open", tactic="intro k", **{"from": branch["fork"]})
        assert "intro c" in child["patch"] and "intro k" in child["patch"]
        send("abandon", "abandoned", **{"from": child["fork"]})
        send("commit", "stale", **{"from": child["fork"]})
        ready = send("try", "checked", tactic="exact correct")
        changed = starter + "-- external change\n"
        proof.write_text(changed)
        send("commit", "stale", **{"from": ready["fork"]})
        assert proof.read_text() == changed
        state = send("state", "open")
        assert state["snapshot"] != goals["snapshot"]
        assert state["goals"][0]["id"] != goal["id"]
        assert "external change" in send("diff", "compared")["diff"]
        # Queue cancellation for the next worker request, without relying
        # on the host scheduler to beat a speculative tactic.
        cli("cancel", expect="cancelling")
        send("try", "interrupted", tactic="exact correct")
        send("state", "interrupted")
        assert proof.read_text() == changed
        assert send("reload", "open")["snapshot"] == state["snapshot"]
        proof.write_text(solved)
        send("state", "checked")

    def revise(text):
        source.write_text(text)
        old = imported.read_text()
        cli("replay", expect="stale", exit_code=1)
        preview = cli("generate", expect="stale", exit_code=1)
        assert preview["diff"] and preview["provenance"] and imported.read_text() == old
        assert cli("generate", "--apply", expect="generated")["created"] == []
        assert imported.read_text() != old and proof.read_text() == solved and spec.read_text() == claim
        return preview["provenance"]

    # The same code with reversed operands and comparison has the same
    # mathematical result. The translation and implementation lock change.
    preserving = replace_once(original, "lo < hi", "hi > lo")
    assert "hi > lo" in revise(preserving)
    cli("check", "--changed", expect="checked")
    cli("check", "--fresh", expect="checked")
    drift = cli("verify", expect="stale", exit_code=1)
    assert "--update-source" in drift["message"]
    second = cli("lock", "--update-source", expect="locked")
    assert first["lock"] != second["lock"] and first["statement"] == second["statement"]
    verify("verify", second)

    # A changed comparison must fail on the original, unchanged property.
    incorrect = replace_once(preserving, "data[mid] < key", "data[mid] <= key")
    assert "data[mid] <= key" in revise(incorrect)
    cli("lock", "--update-source", expect="locked")
    failed = cli("verify", expect="lean_error", exit_code=1)
    assert "partition the observed comparison" in str(failed["diagnostics"])
    revise(original)
    restored = cli("lock", "--update-source", expect="locked")
    assert restored["lock"] == first["lock"]

    # Imported definitions cannot be edited, even with generate --apply.
    genuine = imported.read_text()
    imported.write_text(genuine + "-- manual change\n")
    for args in [("replay",), ("generate", "--apply")]:
        assert "manual change" in cli(*args, expect="stale", exit_code=1)["diff"]
    assert imported.read_text() != genuine
    imported.write_text(genuine)

    # Well-typed Lean is insufficient. The exact claim and a transitive
    # dependency audit are checked before independent kernel replay.
    proof.write_text("import Spec\ntheorem App.result : True := trivial\n")
    wrong = cli("verify", expect="rejected", exit_code=1)
    assert "App.result" in str(wrong["diagnostics"])
    proof.write_text("""import Spec
namespace App
axiom concealed : Claim program
theorem helper : Claim program := concealed
theorem result : Claim program := helper
end App
""")
    hidden = cli("verify", expect="rejected", exit_code=1)
    assert "unapproved assumption App.concealed" in str(hidden["diagnostics"])
    proof.write_text(solved)
    unused = folder / "Unused.lean"
    unused.write_text("import Spec\naxiom App.unused : False\n")
    other = cli("verify", expect="rejected", exit_code=1)
    assert "unapproved assumption App.unused" in str(other["diagnostics"])
    unused.unlink()

    agreed = lock.read_text()
    spec.write_text(replace_once(claim, "key ≤ x", "key < x"))
    for args in [("verify",), ("lock", "--update-source")]:
        changed = cli(*args, expect="stale", exit_code=1)
        assert "--revision" in changed["message"] and "key < x" in changed["diff"]
    assert lock.read_text() == agreed
    spec.write_text(claim)
    verify("replay", first)
    # An independently changed input to elaboration, with identical Spec source.
    parameter = app / "param.txt"
    parameter.write_text("first")
    spec.write_text(claim + f'''
elab "external_parameter" : term => do
  return Lean.mkStrLit (← IO.FS.readFile "{parameter}")
def App.parameter : String := external_parameter
''')
    cli("lock", "--revision", expect="locked")
    parameter.write_text("second")
    change = cli("verify", expect="stale", exit_code=1)
    assert "elaboratedSpec" in change["diff"]


if __name__ == "__main__":
    exercise(Path(sys.argv[1]))
