"""Installed-only regression. All verification and task operations use the native CLI."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import time


def run(sdk, root, name):
    exe = sdk / "bin/theseus"
    original = sdk / "examples/terminal/tasks" / name
    app = root / name
    target = app / "verification" / name
    app.mkdir()
    for f in original.iterdir():
        if f.suffix in (".cpp", ".hpp", ".txt"):
            shutil.copy(f, app / f.name)
    subprocess.run(["cmake", "-S", ".", "-B", "build", "-G", "Ninja",
                    "-DCMAKE_CXX_COMPILER=clang++-22"], cwd=app, check=True)
    subprocess.run(["cmake", "--build", "build"], cwd=app, check=True)
    observations = []

    def cli(*args, expect=None, cwd=app):
        start = time.monotonic()
        p = subprocess.run([exe, *args, "--json"], cwd=cwd, text=True, capture_output=True, timeout=360)
        data = json.loads(p.stdout)
        code = data["status"]
        obs = dict(command=list(map(str, args)), status=code, exit=p.returncode,
                   seconds=round(time.monotonic() - start, 3), kernel_ms=data.get("kernel_ms"))
        print(obs, flush=True)
        observations.append(obs)
        (app / "observations.json").write_text(json.dumps(observations, indent=2))
        (app / f"reply-{len(observations)}.json").write_text(p.stdout)
        assert data["schema"] == "theseus.project/v1"
        if expect == "failure":
            assert p.returncode and code != "verified", data
        else:
            assert not p.returncode and code == expect, str(data)[:1800]
        return data

    def task(*args, **kwargs):
        return cli("task", *args, **kwargs)

    cli("init", expect="initialized")
    signature = "main()" if name == "stamp" else "dutch_flag(int*, int)"
    cli("inspect", "--target", name, "--function", signature, expect="selected")
    cli("generate", expect="generated")
    for file in ("Spec.lean", "Proof.lean", "tasks.json"):
        shutil.copy(original / file, target / file)
    cli("lock", expect="locked")
    task("compose", expect="failure")
    if name == "stamp":
        # Check with the provider, helper and representation all absent.
        client = root / "client"
        task("export", "Client", "--out", client, expect="exported")
        assert not (client / "TaskProvider.lean").exists()
        assert "App.API" in (client / "question.json").read_text()
        shutil.copy(original / "TaskClient.lean", client)
        report = task("worker", client, cwd=root, expect="conditional")
        assert report["nodes"]["Client"]["open"] == ["Provider", "Representation", "Store"]
        task("check", "Client", "--from", client, expect="conditional")
        # A competing answer must never displace a checked result on failure.
        (client / "TaskClient.lean").write_text("import Spec\ntheorem Answers.Client : True := trivial\n")
        assert task("check", "Client", "--from", client, expect="failure")["status"] == "blocked"
        failed = task("check", "Client", "--from", client, "--replace", expect="failure")
        assert failed["status"] == "rejected"
        assert failed["nodes"]["Client"]["status"] == "conditional"
        assert (target / "TaskClient.lean").read_bytes() == (original / "TaskClient.lean").read_bytes()
        for n in ["Provider", "Store", "Representation"]:
            file = "Task" + n + ".lean"
            shutil.copy(original / file, target / file)
            task("check", n, expect="checked" if n == "Representation" else "conditional")
        proof = target / "TaskProvider.lean"
        valid = proof.read_text()
        proof.write_text(valid.replace("exact update xs j bound", "exact (suffix 7).step xs j bound"))
        report = task("check", "Provider", expect="failure")
        assert "footprint" in str(report)
        assert report["nodes"]["Provider"]["status"] == "rejected"
        assert report["nodes"]["Client"]["open"] == ["Provider"]
        proof.write_text(valid)
    else:
        # Change just one edge at a time. Never fold the controls into the target.
        path = target / "tasks.json"
        baseline = path.read_text()
        for mutate, why in [
            ({"Exchange": {"needs": ["Red"]}}, "circular"),
            ({"Red": {"shared": ["index"]}}, "shared unknowns"),
            ({"Red": {"exclusive": ["cell"]}, "Blue": {"exclusive": ["cell"]}}, "exclusive"),
        ]:
            doc = json.loads(baseline)
            for key, fields in mutate.items():
                doc["tasks"][key].update(fields)
            path.write_text(json.dumps(doc))
            assert why in str(task("graph", expect="failure")).lower()
        path.write_text(baseline)
        exchange = target / "TaskExchange.lean"
        exchange.write_text("import Spec\ntheorem Answers.Exchange : True := trivial\n")
        bad = task("check", "Exchange", expect="failure")
        assert "App.Exchange" in str(bad)
        assert bad["nodes"]["Exchange"]["status"] == "rejected"
        # Even a definitionally equal alias is not the requested named edge.
        good = (original / exchange.name).read_text()
        exchange.write_text(good.replace("theorem Answers.Exchange : App.Exchange",
                                         "abbrev Alias := App.Exchange\ntheorem Answers.Exchange : Alias"))
        bad = task("check", "Exchange", expect="failure")
        assert "expected conclusion App.Exchange" in str(bad)
        # A worker cannot supply its own definition of a missing premise.
        doc = json.loads(baseline)
        doc["tasks"]["Phantom"] = {"needs": [], "site": "missing public premise"}
        doc["tasks"]["Exchange"]["needs"] = ["Phantom"]
        path.write_text(json.dumps(doc))
        exchange.write_text(good.replace(
            "theorem Answers.Exchange : App.Exchange := by",
            "def App.Phantom : Prop := True\ntheorem Answers.Exchange : App.Phantom → App.Exchange := by\n  intro _"))
        bad = task("check", "Exchange", expect="failure")
        assert "expected App.Phantom in Spec" in str(bad)
        path.write_text(baseline)
        exchange.write_text("import Spec\naxiom hidden : App.Exchange\n"
                            "theorem Answers.Exchange : App.Exchange := hidden\n")
        bad = task("check", "Exchange", expect="failure")
        assert "unapproved assumption" in str(bad)
        old = root / "old"
        task("export", "Red", "--out", old, expect="exported")
        shutil.copy(original / "TaskRed.lean", old)
        task("worker", old, cwd=root, expect="conditional")
        revision = (old / "request.json").read_text()
        altered = json.loads(revision)
        altered["revision"] = ""
        (old / "request.json").write_text(json.dumps(altered))
        assert task("worker", old, cwd=root, expect="failure")["status"] == "stale"
        (old / "request.json").write_text(revision)
        for n in ["Exchange", "Blue", "White"]:
            file = "Task" + n + ".lean"
            shutil.copy(original / file, target / file)
        missing = task("compose", expect="failure")
        assert missing["missing"] == ["Red"]
        cli("verify", expect="failure")
        # Propose an independently implied upper bound, invalidating Red.
        spec = target / "Spec.lean"
        spec.write_text(spec.read_text().replace("lo ≤ mid ∧ mid ≤ hi", "lo ≤ hi ∧ lo ≤ mid ∧ mid ≤ hi"))
        assert "lo ≤ hi" in task("diff", old, expect="compared")["changes"]["Spec.lean"]
        assert task("check", "Red", "--from", old, expect="failure")["status"] == "stale"
        assert not (target / "TaskRed.lean").exists()
        cli("lock", expect="failure")
        cli("lock", "--revision", expect="locked")
        red = root / "red"
        task("export", "Red", "--out", red, expect="exported")
        shutil.copy(original / "TaskRed.lean", red)
        task("check", "Red", "--from", red, expect="conditional")
    graph = task("compose", expect="composed")["nodes"]
    assert all(node["status"] == "closed" for node in graph.values())
    if name == "stamp":
        receipt = target / ".tasks/Provider.json"
        metadata = json.loads(receipt.read_text())
        metadata["tools"] = "previous SDK"
        receipt.write_text(json.dumps(metadata))
        feedback = task("graph", expect="graph")["nodes"]
        assert feedback["Provider"]["status"] == "stale"
        assert feedback["Client"]["status"] == "conditional"
        assert feedback["Client"]["open"] == ["Provider"]
        # Receive the same source in prerequisite order with no receipts.
        # Typed assembly is insensitive to directory and submission order.
        first = (target / "Tasks.lean").read_bytes()
        (target / ".tasks").rename(app / "earlier-feedback")
        for path in target.glob("Task*.lean"):
            path.rename(app / path.name)
        for n in ["Representation", "Store", "Provider", "Client"]:
            (app / f"Task{n}.lean").rename(target / f"Task{n}.lean")
        assert task("compose", expect="composed")["nodes"] == graph
        assert (target / "Tasks.lean").read_bytes() == first
    result = cli("verify", expect="verified")
    assert {"Tasks", "Proof", "TerminalAudit"} <= set(result["replayed"])
    if name == "flag":
        before = [g for g in result["goals"] if g["point"]["line"] == 9]
        after = [g for g in result["goals"] if g["point"]["line"] == 13]
        assert len(before) == len(after) == 2
        aliases = [next(v["type"] for v in g["locals"] if v["name"] == "coincident") for g in before]
        assert sum("Not" in h for h in aliases) == 1
        assert all(g["point"]["position"] == "after" and ".set" in g["target"] for g in after)
        original_cpp = (app / "flag.cpp").read_text()
        (app / "flag.cpp").write_text(original_cpp.replace("a[mid] = tmp;", "a[mid] = a[lo];", 1))
        cli("verify", expect="failure")
        cli("generate", "--apply", expect="generated")
        task("compose", "--replace", expect="composed")
        cli("lock", "--update-source", expect="locked")
        invalid = cli("verify", expect="failure")
        assert invalid["status"] != "stale"
        return

    caller = target / "TaskClient.lean"
    original_header = (app / "stamp.hpp").read_text()
    for value in ("5 + 1", "7"):
        (app / "stamp.hpp").write_text(original_header.replace("= 6;", "= " + value + ";"))
        assert cli("verify", expect="failure")["status"] == "stale"
        cli("generate", "--apply", expect="generated")
        assert task("graph", expect="graph")["nodes"]["Provider"]["status"] == "stale"
        cli("lock", "--update-source", expect="locked")
        assert task("compose", expect="failure")["status"] == "blocked"
        if value == "7":
            bad = task("compose", "--replace", expect="failure")
            assert bad["stage"] == "TaskProvider", bad
            assert bad["nodes"]["Provider"]["status"] == "rejected"
            cli("verify", expect="failure")
        else:
            task("compose", "--replace", expect="composed")
            cli("replay", expect="verified")
        assert caller.read_bytes() == (original / "TaskClient.lean").read_bytes()


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("sdk", type=Path)
    parser.add_argument("--case", choices=("stamp", "flag"))
    args = parser.parse_args()
    work = Path(tempfile.mkdtemp(prefix="theseus-tasks-"))
    print("Application and raw output:", work, flush=True)
    for case in ([args.case] if args.case else ["stamp", "flag"]):
        run(args.sdk.resolve(), work, case)
