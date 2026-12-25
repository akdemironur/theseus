"""End-to-end interface regression. Run after lake build theseus Theseus.SDK Theseus.Interface.Search."""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile


repo = Path(__file__).resolve().parents[2]
cli = repo / ".lake/build/bin/theseus"
driver = repo / "scripts/theseus-interface"
fixture = Path(__file__).parent.resolve() / "score"


def invoke(*cmd, reject=None):
    p = subprocess.run(cmd, cwd=root, text=True, capture_output=True, timeout=420)
    if reject:
        assert p.returncode != 0 and reject in p.stdout + p.stderr, (p.stdout, p.stderr)
        print("rejected", reject, flush=True)
        return
    assert p.returncode == 0, (p.stdout, p.stderr)
    result = json.loads(p.stdout)
    print(Path(cmd[0]).name, result["status"], flush=True)
    return result


def study(*args, **kwargs):
    return invoke(driver, "--target", "score", "--json", "--expect-lock", digest, *args, **kwargs)


def prepare():
    compiler = shutil.which("clang++-22") or shutil.which("clang++")
    (root / "compile_commands.json").write_text(json.dumps([dict(directory=str(root),
        file=str(cpp), arguments=[compiler, "-std=c++20", "-c", str(cpp)])]))
    invoke(cli, "init", "--json")
    invoke(cli, "inspect", "--function", "score(int)", "--target", "score", "--json")
    invoke(cli, "generate", "--json")
    for name in ("Spec.lean", "Rules.lean"):
        shutil.copyfile(fixture / name, target / name)
    data = invoke(cli, "lock", "--json")
    assert data["boundary"]["profile"] == "semantic"
    return data["lock"]


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp).resolve()
    cpp = root / "score.cpp"
    target = root / "verification/score"
    shutil.copyfile(fixture / cpp.name, cpp)
    digest = prepare()
    original = (target / "Proof.lean").read_bytes()
    a = study("--out", "limited")
    assert a["status"] == "insufficient_abstraction" and len(a["conflict"]) == 2
    assert {a["rows"][i]["expected"] for i in a["conflict"]} == {0, 1}
    assert a["minimum"]["mask"] == [1] and a["minimum"]["price"] == 1
    assert [i["index"] for i in a["conditions"]] == a["conflict"]
    assert "missing" in a["theorems"] and "optimal" in a["theorems"]
    assert (target / "Proof.lean").read_bytes() == original
    assert study("--replay", "limited") == a
    b = study("--mask", "1", "--out", "sufficient")
    assert b["status"] == "verified" and b["table"] == a["minimum"]["table"]
    assert a["rules"] == b["rules"] and a["lock"] == b["lock"] == digest
    shutil.copyfile(root / "sufficient/Proof.lean", target / "Proof.lean")
    trust = invoke(cli, "trust", "--expect-lock", digest, "--json")
    assert trust["trust"]["replay"] == "empty-kernel"
    u = study("--nodes", "1", "--out", "cut")
    assert u["status"] == "unknown" and all(row["cuts"] == ["nodes"] for row in u["rows"])
    assert not (root / "cut/Proof.lean").exists()
    with (root / "limited/Proof.lean").open("a") as file:
        file.write("-- changed\n")
    study("--replay", "limited", reject="different Proof.lean")
    study("--expect-rules", "0"*64, reject="different Rules.lean")
    cpp.write_text(cpp.read_text() + "\n// changed\n")
    study(reject="stale")

with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp).resolve()
    cpp = root / "score.cpp"
    target = root / "verification/score"
    cpp.write_text("""int first(int a, int b) { return a; }
int score(int x) {
  int result = 0;
  if (x > 0) result = 1;
  return first(result++, result++);
}
""")
    digest = prepare()
    a = study("--out", "bug")
    assert a["status"] == "incorrect" and a["actual"] == ["normal", "1"]
    assert a["rows"][0]["first"] == ["normal", "0"] and 1 in a["path"]
    assert any("first" in choice["site"] and choice["branch"] == 1 for choice in a["choices"])
    assert "violation" in a["theorems"] and "incorrect" in a["theorems"]
    u = study("--arity", "1")
    assert u["status"] == "unknown" and "arity" in u["rows"][0]["cuts"]
