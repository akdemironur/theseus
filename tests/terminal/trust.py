"""Run from theseus/ with python3 tests/terminal/trust.py [path/to/theseus]."""
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


SPEC = """import Imported
import Theseus.Behavior
import Theseus.RollbackTrace

open Theseus
namespace App

def Claim (p : Program) : Prop :=
  ∀ (i : Info) (k : Code) (vs : Stack) (m : Memory),
    Behavior.MustReach p (.live (.invoke i symbol [] :: k) vs m)
      (invoke p i symbol [] k vs m) (fun x y => RollbackTrace.observe x y = [])

end App
"""

PROOF = """import Spec
import Theseus.Logic.SegmentSound
open Theseus Theseus.Logic
namespace App
theorem result : Claim program := by
  intro i k vs m
  apply To.sound
  exact Segment.one rfl rfl
end App
"""

# Even a reference confined to a constructor type must be visible to the audit.
LIBRARY = SPEC.replace("import Theseus.RollbackTrace", "import Theseus.Logic.Segment").replace(
    "def Claim", """inductive Hidden (p : Program) : Prop where
  | mk : Logic.To p (.final (.normal 0)) (.final (.normal 0)) → Hidden p

def Claim""").replace("  ∀ (i", "  Hidden p ∧ ∀ (i")


def exercise(app, exe):
    def cli(*args, status, binary=exe):
        run = subprocess.run([binary, *args, "--json"], cwd=app, text=True,
                             capture_output=True, timeout=360)
        data = json.loads(run.stdout)
        print(args[0], data["status"], flush=True)
        assert data["status"] == status, (run.stderr, str(data)[:1800])
        assert (run.returncode != 0) == (status in {"stale", "rejected", "invalid_input"})
        if run.returncode:
            assert "trust" not in data and "replayed" not in data
        return data

    def standalone(digest, failure=None, *, review=False):
        args = ["lake", "env", "lean", "--run", "../scripts/Trust.lean"]
        run = subprocess.run([*args, *(["--review"] if review else []), case, digest],
                             cwd="core", capture_output=True, text=True, timeout=360)
        if failure:
            assert run.returncode != 0 and failure in run.stderr, (run.stdout, run.stderr)
            assert not run.stdout.strip(), run.stdout
        else:
            assert run.returncode == 0, (run.stdout, run.stderr)
            data = json.loads(run.stdout)
            assert data["lock"] == digest and data["statement"] == agreement["boundary"]
            if review:
                assert data["review"] == "statement-only" and "replay" not in data and "proof" not in data
            else:
                assert data["replay"] == "empty-kernel"

    cpp, header = app / "demo.cpp", app / "demo.hpp"
    header.write_text("int value() { return 17; }\n")
    cpp.write_text('#include "demo.hpp"\nint demo() { return value(); }\nint demo(int x) { return x; }\n')
    compiler = shutil.which("clang++-22") or shutil.which("clang++")
    (app / "compile_commands.json").write_text(json.dumps([dict(
        directory=str(app), file=str(cpp), arguments=[compiler, "-std=c++20", "-c", str(cpp)])]))
    cli("init", status="initialized")
    cli("inspect", "--function", "demo()", "--target", "demo", status="selected")
    cli("generate", status="generated")
    case = app / "verification/demo"
    spec, proof, lock = (case / f for f in ["Spec.lean", "Proof.lean", "contract.lock.json"])
    spec.write_text(SPEC)
    agreement = cli("lock", status="locked")
    expected = agreement["lock"]
    assert agreement["boundary"]["profile"] == "semantic"
    model = json.loads(subprocess.check_output(
        ["lake", "env", "lean", "--run", "../scripts/Trust.lean", "--model"], cwd="core"))
    assert len(model["model"]) == 64 and model["model"] == agreement["boundary"]["model"]
    assert model["modules"] == agreement["boundary"]["modules"]
    assert 0 < model["reachable"] <= model["declarations"]
    # The statement is independently reviewable before anyone writes a proof.
    proof.unlink()
    standalone(expected, review=True)
    proof.write_text(PROOF)
    cli("trust", "--expect-lock", "bad", status="invalid_input")
    cli("replay", "--expect-lock", "0" * 64, status="stale")
    verified = cli("trust", "--expect-lock", expected, status="verified")
    report = verified["trust"]
    assert len(verified["installation"]) == 64
    assert report["statement"] == agreement["boundary"]
    assert report["statement"]["outside"] == [] and report["statement"]["missing"] == []
    statement_modules = set(report["statement"]["modules"])
    assert {"Theseus.Evaluation", "Theseus.Publication", "Theseus.Unwinding"} <= statement_modules
    assert not {"Theseus.ScalarChoices", "Theseus.ScalarMachine", "Theseus.Concurrency",
                "Theseus.MemoryLaws", "Theseus.ControlSteps"} & statement_modules
    assert "Theseus.Logic.SegmentSound" in report["proof"]["modules"]
    assert "Theseus.Logic.SegmentSound" not in report["statement"]["modules"]
    assert report["replay"] == "empty-kernel"
    assert not {"Theseus.Ledger", "Theseus.CoreRules", "Theseus.Explore"} & set(report["proof"]["modules"])
    # An installed SDK and its larger build tree have different inventories.
    # Both must accept the same contract with the same translator and model.
    checkout = Path(".lake/build/bin/theseus").resolve()
    if exe != checkout and checkout.is_file():
        other = cli("trust", "--expect-lock", expected, status="verified", binary=checkout)
        assert other["installation"] != verified["installation"]
        assert other["lock"] == expected and other["trust"]["proof"] == report["proof"]
    standalone(expected)
    original = lock.read_text()
    # Check both translation inputs and an actual sibling overload against
    # the same approved digest, without refreshing the generated program.
    for source, old, new in [(header, "17", "18"), (cpp, "return value()", "return 19")]:
        text = source.read_text()
        source.write_text(text.replace(old, new))
        cli("trust", "--expect-lock", expected, status="stale")
        source.write_text(text)
    overload = cli("inspect", "--function", "demo(int)", "--target", "demo", status="selected")
    cli("trust", "--expect-lock", expected, status="stale")
    plain = subprocess.run([exe, "trust", "--expect-lock", expected], cwd=app, text=True,
                           capture_output=True, timeout=360)
    assert plain.returncode and plain.stdout.startswith("stale "), (plain.stdout, plain.stderr)
    assert "verified" not in plain.stdout and "replay passed" not in plain.stdout
    cli("inspect", "--function", "demo()", "--target", "demo", status="selected")
    assert lock.read_text() == original
    # Even a matching digest cannot make the selected declaration disagree
    # with the symbol in the compiled translation.
    wrong = json.loads(original)
    wrong["selection"]["key"] = overload["key"]
    raw = json.dumps(wrong, sort_keys=True, ensure_ascii=False, separators=(",", ":"))
    lock.write_text(raw)
    standalone(sha256(raw.encode()).hexdigest(), "Imported symbol differs", review=True)
    changed = json.loads(original)
    changed["boundary"]["model"] = "0" * 64
    lock.write_text(json.dumps(changed))
    cli("replay", status="stale")
    standalone(expected, "differs from the supplied digest")
    lock.write_text(original)
    spec.write_text(SPEC.replace("observe x y = []", "observe x y ≠ []"))
    cli("trust", "--expect-lock", expected, status="stale")
    cli("lock", "--update-source", status="stale")
    standalone(expected, "Spec.lean differs")
    standalone(expected, "Spec.lean differs", review=True)
    spec.write_text(SPEC)
    proof.write_text("""import Spec
axiom hidden : App.Claim App.program
theorem App.result : App.Claim App.program := hidden
""")
    standalone(expected, "Unapproved assumption hidden")
    bad = cli("trust", "--expect-lock", expected, status="rejected")
    assert "unapproved assumption hidden" in str(bad["diagnostics"])
    proof.write_text("import Spec\ntheorem App.result : True := trivial\n")
    standalone(expected, "Expected App.result")
    bad = cli("trust", "--expect-lock", expected, status="rejected")
    assert "App.result" in str(bad["diagnostics"])
    spec.write_text(LIBRARY)
    proof.write_text(PROOF.replace("  intro", "  refine ⟨.mk .refl, ?_⟩\n  intro"))
    cli("replay", status="stale")
    library = cli("lock", "--revision", status="locked")["boundary"]
    assert library["profile"] == "library" and library["missing"] == []
    assert "Theseus.Logic.Segment" in library["outside"]
    assert "trust" not in cli("verify", status="verified")
    cli("trust", status="rejected")
    assert (case / "history" / (expected + ".json")).read_text() == original
    # The abstract relation and the executable scheduler share a namespace.
    # Importing the scheduler is harmless. Using it in the claim crosses the boundary.
    with_choices = SPEC.replace("import Theseus.RollbackTrace", "import Theseus.ScalarChoices")
    spec.write_text(with_choices)
    imported = cli("lock", "--revision", status="locked")["boundary"]
    assert imported == agreement["boundary"]
    spec.write_text(with_choices.replace(
        "  ∀ (i", "  Scalar.choices true (.done .unit) = [] ∧ ∀ (i"))
    executable = cli("lock", "--revision", status="locked")["boundary"]
    assert executable["profile"] == "library" and executable["missing"] == []
    assert "Theseus.ScalarChoices" in executable["outside"]
    # Step and Policy both mention .all internally, even on a fixed-only claim.
    spec.write_text("""import Imported
import Theseus.Semantics
open Theseus
namespace App
def Claim (p : Program) : Prop :=
  ∀ (i : Info) (k : Code) (vs : Stack) (m : Memory),
    Step p .fixed (.live (.invoke i symbol [] :: k) vs m) (invoke p i symbol [] k vs m)
end App
""")
    fixed = cli("lock", "--revision", status="locked")
    assert fixed["boundary"]["profile"] == "library"
    assert fixed["boundary"]["missing"] == ["Theseus.Policy.all"]
    proof.write_text("""import Spec
theorem App.result : App.Claim App.program := by
  intro i k vs m
  exact Theseus.Step.invoke rfl
""")
    bad = cli("trust", "--expect-lock", fixed["lock"], status="rejected")
    assert bad["boundary"] == fixed["boundary"]
    standalone(fixed["lock"], "does not meet the semantic boundary")

    # Compose a real task and import it, then prove the original claim
    # independently. Imports alone cannot satisfy a locked proof dependency.
    spec.write_text(SPEC + "\ndef App.Direct : Prop := Theseus.isVirtual App.symbol = false\n")
    (case / "tasks.json").write_text(json.dumps({
        "version": 1, "tasks": {"Direct": {"needs": [], "site": "demo.cpp:2"}}}))
    (case / "TaskDirect.lean").write_text("import Spec\ntheorem Answers.Direct : App.Direct := rfl\n")
    task = cli("lock", "--revision", status="locked")
    assert task["boundary"]["profile"] == "semantic"
    cli("task", "compose", status="composed")
    proof.write_text(PROOF.replace("import Spec", "import Tasks"))
    bad = cli("trust", "--expect-lock", task["lock"], status="rejected")
    assert "missing required dependency Answers.Direct" in str(bad["diagnostics"])
    standalone(task["lock"], "Missing task dependency Answers.Direct")


if __name__ == "__main__":
    subprocess.run(["lake", "build", "Theseus.Logic.SegmentSound"], cwd="core", check=True)
    with tempfile.TemporaryDirectory() as root:
        binary = Path(sys.argv[1] if len(sys.argv) > 1 else ".lake/build/bin/theseus")
        exercise(Path(root).resolve(), binary.resolve(strict=True))
