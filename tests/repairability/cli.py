"""Run the complete repair command against the checkout or an installed SDK."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


repo = Path(__file__).resolve().parents[2]
exe = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else repo / ".lake/build/bin/theseus"


def exercise(app):
    def run(*args, expect, fail=False):
        proc = subprocess.run([exe, *args, "--json"], cwd=app, text=True,
                              capture_output=True, timeout=900, env=dict(os.environ, LEAN_NUM_THREADS="1"))
        data = json.loads(proc.stdout)
        print(*args[:2], data["status"], flush=True)
        assert (proc.returncode != 0) == fail and data["status"] == expect, (
            args, proc.stderr, data.get("message"), data.get("diagnostics"), data.get("log"))
        return data

    cpp = app / "decoder.cpp"
    shutil.copyfile(repo / "examples/interface/decoder.cpp", cpp)
    clang = shutil.which("clang++-22") or shutil.which("clang++")
    (app / "compile_commands.json").write_text(json.dumps([dict(
        directory=str(app), file=str(cpp), arguments=[clang, "-std=c++20", "-c", str(cpp)])]))
    run("init", expect="initialized")
    run("inspect", "--function", "accept(int, int)", "--target", "gate", expect="selected")
    run("generate", expect="generated")
    gate = app / "verification/gate"
    request = dict(cases=[dict(args=[224, 128], expected=0), dict(args=[225, 128], expected=1)])
    (gate / "repair.json").write_text(json.dumps(request))

    def snapshot():
        return {f.name: f.read_bytes() for f in gate.iterdir() if f.is_file()}

    before = snapshot()
    ask = ["repairability", "--target", "gate", "--editable", "in_range"]
    run("repairability", expect="invalid_input", fail=True)
    run(*ask, "--editable", "in_range", expect="invalid_input", fail=True)
    run(*ask, "--arity", "8", expect="invalid_input", fail=True)
    run(*ask, "--out", "verification", expect="invalid_input", fail=True)
    run("repairability", "--editable", "missing", expect="invalid_input", fail=True)
    impossible_labels = dict(cases=[dict(args=[224, 128], expected=n) for n in (0, 1)])
    (app / "bad.json").write_text(json.dumps(impossible_labels))
    run(*ask, "--request", "bad.json", expect="invalid_input", fail=True)
    for invalid in [
        dict(request, reference="in_range"),
        dict(reference="in_range", inputs=[], permutations=[224, 128]),
        dict(reference="in_range", inputs=[[224]]),
        dict(reference="in_range", inputs=[[224, 2**31]]),
        dict(reference="in_range", permutations=list(range(8))),
        dict(reference="not_imported", inputs=[[224, 128]]),
        dict(request, memory=dict(regions=[dict(arg=0)])),
        dict(request, returns=[]),
        dict(request, actions=[dict(result=0, writes=[1])]),
        dict(request, returns=[0], actions=[dict(result=0, writes=[])]),
        dict(request, returns=[0], bound=True),
        dict(cases=[dict(entry="in_range", args=[225, 128], expected=1)]),
    ]:
        (app / "bad.json").write_text(json.dumps(invalid))
        run(*ask, "--request", "bad.json", expect="invalid_input", fail=True)
    unknown = run(*ask, "--request", gate / "repair.json", "--arity", "1",
                  "--out", "cut", expect="unknown")
    assert "lock" not in unknown and "trust" not in unknown
    assert not (app / "cut/Proof.lean").exists()
    run("trust", "--bundle", "cut", expect="missing_input", fail=True)

    # The original accept has two normal answers on this input. Using its
    # first schedule as a reference would certify the wrong contract.
    ref = app / "reference.json"
    ref.write_text(json.dumps(dict(reference="accept", inputs=[[224, 128]])))
    inconclusive = run(*ask, "--request", ref, expect="unknown")
    assert "lock" not in inconclusive
    ref.write_text(json.dumps(dict(reference="in_range", inputs=[[224, 128], [225, 128]])))
    run(*ask, "--request", ref, "--nodes", "1", expect="unknown")
    comparison = run(*ask, "--request", ref, "--out", "compared", expect="impossible")
    assert comparison["derivedCases"] == [[[224, 128], 0], [[225, 128], 1]]
    assert comparison["counterexample"]["actual"] == 1
    assert comparison["counterexample"]["expected"] == 0
    assert comparison["trust"]["replay"] == "empty-kernel"
    assert "Correct p referenceCases" in (app / "compared/Spec.lean").read_text()
    assert before == snapshot()

    report = run(*ask, "--out", "answer", expect="impossible")
    dst = app / "answer"
    assert report["inhabited"] is True
    digest = report["lock"]
    left, right = report["conflict"]
    assert left["key"] == right["key"] and left["key"][1] == [225, 128]
    assert left["expected"] != right["expected"]
    assert sorted([left["input"], right["input"]]) == [[224, 128], [225, 128]]
    assert report["replayed"] == ["Imported", "Spec", "Proof", "TerminalAudit"]
    assert report["trust"]["replay"] == "empty-kernel"
    assert report["boundary"]["profile"] == "semantic"
    assert not report["boundary"]["outside"] and not report["boundary"]["missing"]
    assert report["translation"] == json.loads((gate / "source.json").read_text())["translation"]
    assert report["bundle"] == "."
    assert json.loads((dst / "query.json").read_text())["request"] == request
    assert json.loads((dst / "repair.json").read_text()) == request
    assert json.loads((dst / "report.json").read_text())["lock"] == digest
    assert (dst / "Imported.lean").read_bytes() == before["Imported.lean"]
    assert (dst / "Spec.lean").read_bytes() != before["Spec.lean"]
    assert before == snapshot(), "search must not relock or edit the user's proof"

    replay = ["--target", "gate", "--bundle", "answer", "--expect-lock"]
    for cmd in ("verify", "replay", "trust"):
        checked = run(cmd, *replay, digest, expect="verified")
        assert checked["lock"] == digest and checked["trust"]["replay"] == "empty-kernel"
    run("trust", *replay, "0" * 64, expect="stale", fail=True)
    # An impossibility bundle cannot acquire an unbound C++ candidate.
    (dst / "candidate.cpp").write_text("int example() {return 1;}\n")
    run("trust", *replay, digest, expect="stale", fail=True)
    (dst / "candidate.cpp").unlink()
    spec = dst / "Spec.lean"
    original = spec.read_bytes()
    spec.write_bytes(original + b"\n-- Changed claim file\n")
    run("trust", *replay, digest, expect="stale", fail=True)
    spec.write_bytes(original)
    proof = dst / "Proof.lean"
    original = proof.read_bytes()
    proof.write_text("import Spec\ntheorem App.result : App.Claim App.program := by sorry\n")
    run("trust", *replay, digest, expect="lean_error", fail=True)
    proof.write_bytes(original)
    cpp.write_text(cpp.read_text().replace("lead++, lead++", "lead, lead"))
    run("trust", *replay, digest, expect="stale", fail=True)
    assert before == snapshot()


if __name__ == "__main__":
    with TemporaryDirectory(prefix="theseus-repair-") as directory:
        exercise(Path(directory).resolve())
