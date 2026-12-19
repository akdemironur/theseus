"""Check dedicated invocations and replay only the three fixed --fixture clients."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory, mkdtemp
from types import SimpleNamespace

ROOT = Path.cwd()
sys.path[:0] = [str(ROOT / p) for p in ("scripts", "fuzz", "tests")]
from framework_measure import explicit_invocation, strip_comments
import framework_replay as replay
from framework_replay import digest, read, require
from proof_campaign import check_axioms, translate
import borrowed_clients as borrowed
import circular_clients as circular
import range_clients as ranges
import framework_range as reverse

ROOTS = (
    ("QueueCallerA", "Bounded.callerA"), ("QueueCallerB", "Bounded.callerB"),
    ("OwnerClientA", "Owning.first"), ("OwnerClientB", "Owning.second"),
    ("OwnerClientC", "Owning.alternate"), ("ChainCallerOpen", "Lists.first"),
    ("ChainCallerSample", "Lists.second"), ("CircularWindow", "Circular.callerWindow"),
)

# Missing and ambiguous contracts, and either a wrong answer or a different policy.
CONTROLS = {
    "queue": dict(Missing="check for a unique method", Duplicate="ambiguous borrowed-object contracts",
                  Wrong=".correct"),
    "ring": dict(Missing="⊢ Recover V A", Duplicate="ambiguous contracts", WrongPolicy="check selected method"),
    "reverse": dict(Missing="missing range contract for _Z7reversePii",
                    Duplicate="ambiguous range contract for _Z7reversePii", Wrong=".post"),
}


def invocation(text, name):
    namespaces = re.findall(r"^namespace (\S+)$", strip_comments(text, ".lean"), re.M)
    require(namespaces == [name.rsplit(".", 1)[0]] and explicit_invocation(text, name, "client"),
            f"{name}: expected an isolated by cpp_client")


def invocations():
    require(len(ROOTS) == len(dict(ROOTS)) == len({name for _, name in ROOTS}) == 8,
            "dedicated client inventory")
    for module, name in ROOTS:
        source = ROOT / "Theseus/Applications" / f"{module}.lean"
        invocation(source.read_text(), "Theseus.Applications." + name)
        print(f"{module}: {name}", flush=True)
    print("Checked 8 dedicated cpp_client declarations", flush=True)


def proof_files(folder, family, commands):
    audits = dict(Audit="caller header linked safe witness exactResult wrong")
    positive = {"Program", "Use", "Linked", "Witness"}
    if family == "reverse":
        positive.update(["Adapter", "Body"])
        audits = dict(AdapterAudit="openClient", Audit="bodyAudit witness rejected",
                      LinkAudit="useRange linked exactClient")
    positive.update(audits)
    negative = CONTROLS[family]
    modules = positive | negative.keys()
    expected = modules if family == "reverse" else modules | {"search"}
    require(set(commands) == expected, f"{family}: command inventory")
    require({f.name for f in folder.glob("*.lean")} == {f"{m}.lean" for m in modules}
            and {f.name for f in folder.glob("*.olean*")} == {f"{m}.olean" for m in positive},
            f"{family}: unexpected or missing proof or object")
    files = {}
    for m in sorted(modules):
        cmd = commands[m]
        src, obj = folder / f"{m}.lean", folder / f"{m}.olean"
        require(cmd["cmd"] == ["lake", "env", "lean", "-j1", "-DmaxHeartbeats=25000000",
                               "-R", str(folder), "-o", str(obj), str(src)]
                and cmd["status"] == int(m in negative), f"{family}/{m}: command or status")
        text = src.read_text()
        output = cmd["stdout"] + cmd["stderr"]
        if m in negative:
            require(negative[m] in output and output.count("error: unsolved goals") == 1
                    and output.count("error:") == 1 and "olean_bytes" not in cmd
                    and text != (folder / "Use.lean").read_text(), f"{family}/{m}: wrong rejection")
            continue
        require("error:" not in output and cmd["olean_bytes"] == obj.stat().st_size > 0,
                f"{family}/{m}: unexpected output")
        if m in audits:
            names = audits[m].split()
            ns = "checks" if m == "AdapterAudit" else "Campaign"
            require(re.findall(r"^#print axioms (\S+)$", text, re.M) == names
                    and check_axioms(text, output, ns) == len(names), f"{family}/{m}: incomplete audit")
        files[m] = dict(directory=folder.name, lean_sha256=digest(src), olean_sha256=digest(obj))
    return files


def validate(root, driver, family, point, answer):
    is_range = family == "reverse"
    plan = [None, point, family] if is_range else [None, point]
    folder = root / ("000-reverse" if is_range else "000")
    require([p for p in root.iterdir() if p.is_dir()] == [folder], f"{family}: fixture inventory")
    summary, row, before = (read(p) for p in
                            (root / "summary.json", folder / "result.json", folder / "input.json"))
    require(summary["planned"] == [plan] and summary["sources"] == summary["passed"] == 1
            and summary["failures"] == [], f"{family}: expected one fixed client")
    require(before["stage"] == "prediction" and before["automatic_client"] is False
            and row["stage"] == "pass" and row["automatic_client"] is True and "error" not in row
            and row["assisted_body"] is (family != "ring") and row["point"] == point
            and row["case"] == {"family": family} and row["spec"]["allowed"] == [answer]
            and before == {k: row[k] for k in before} | dict(stage="prediction", automatic_client=False),
            f"{family}: fixture outcome")
    if is_range:
        spec, cpp, key, shape = ranges.fixture()
        require(row["kind"] == family and row["key"] == key and row["shape"] == list(shape)
                and row["spec"] == spec and row["audited"] is True
                and (folder / "Adapter.lean").read_text() == (reverse.FIX / "RangeOpen.lean").read_text()
                and (folder / "Body.lean").read_text() == reverse.proof(family, key)
                and (folder / "Audit.lean").read_text() == reverse.audit(family, answer, False),
                "reverse: changed adapter, body or audit")
        client, theorem, links = ranges.client(family, key, answer), "Campaign.useRange", ()
    else:
        cpp, client, theorem, links = driver.FIXTURE.read_text(), driver.client(answer), "Campaign.caller", driver.LINK
        fuel = "2000" if family == "queue" else "5000"
        objects = driver.sources(answer, True) if family == "queue" else driver.sources(answer, 13, True, False)
        for module, source in zip(("Linked", "Witness", "Audit"), objects, strict=True):
            require((folder / f"{module}.lean").read_text() == source, f"{family}: changed {module}")
        search = row["commands"]["search"]
        require(search["cmd"] == [os.environ["THESEUS"], "--all", "--coalesce", "--fuel", fuel,
                                  "--nodes", "500000", *links, "case.cpp"]
                and search["status"] == 0 and search["stdout"] == f"complete\nok {answer}\n"
                and not search["stderr"], f"{family}: incomplete observation")
    require((folder / "case.cpp").read_text() == cpp and (folder / "Use.lean").read_text() == client,
            f"{family}: wrong source or caller")
    invocation(client, theorem)
    inputs = {"source": "case.cpp", "client": "Use.lean", "program": "Program.lean"}
    if links:
        inputs["header"] = driver.HEADER
    if family == "ring":
        inputs["selection"] = driver.SELECTION
        require(row["loops"] is False and row["spec"]["rejecting_fifo"] == 13, "refill policy")
    for key, path in inputs.items():
        require(digest(folder / path) == row[f"{key}_sha256"], f"{family}: {key} digest")
    # Import again in an empty directory, including stale-input and edited-ID controls.
    with TemporaryDirectory() as work:
        current = Path(work)
        (current / "case.cpp").write_text(cpp)
        for key in ("header", "selection"):
            if key in inputs:
                path = inputs[key]
                (current / path).parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(ROOT / path, current / path)
                require(digest(ROOT / path) == digest(folder / path), f"{family}: stale {key}")
        translate(current, True, links)
        require(digest(current / "Program.lean") == row["program_sha256"], f"{family}: stale translation")
    return folder, proof_files(folder, family, row["commands"])


def check(root, env, driver, family, point, answer):
    folder, files = validate(root, driver, family, point, answer)
    mods = sorted(files)
    report = dict(family=family, status="pending", files=files, stages=[])
    replay.write(root / "replay.json", report)
    limits = SimpleNamespace(seconds=240, rss_mib=0)
    try:
        with TemporaryDirectory() as tmp:
            scratch = Path(tmp)
            local = replay.stage(root, scratch, report, env)
            lines = replay.invoke(root / "inventory.log", ["lean", "--run", replay.INSPECTOR, *mods],
                                  local, limits, report["stages"])
            graph, _ = replay.inventory(lines, scratch, mods)
            for m, entry in graph.items():
                code = (folder / f"{m}.lean").read_text()
                imports = re.findall(r"^import (\S+)$", code, re.M)
                require(entry["constants"] > 0 and set(entry["imports"]) == {"Init", *imports},
                        f"{family}/{m}: object imports")
            report["graph"] = graph
            result = replay.invoke(root / "kernel.log", ["leanchecker", "-v", *mods],
                                   local, limits, report["stages"])
            replay.replay_outputs(result, mods)
        require(proof_files(folder, family, read(folder / "result.json")["commands"]) == files,
                f"{family}: object or source changed during replay")
        report["status"] = "pass"
    finally:
        replay.write(root / "replay.json", report)
    print(f"{family}: replayed {' '.join(mods)}", flush=True)
    return len(mods)


JOBS = ((borrowed, "queue", "interleaved", 71), (ranges, "reverse", "fixture", 40),
        (circular, "ring", "refill", 14))


def main():
    invocations()
    os.environ["THESEUS"] = str(Path(os.getenv("THESEUS", ROOT / ".lake/build/bin/theseus")).resolve())
    env = replay.environment()
    total = 0
    for job in JOBS:
        # The driver's existing CLI must pass before replay. Keep artifacts on failure.
        work = Path(mkdtemp(prefix="fixed-client-")).resolve()
        print(work, flush=True)
        subprocess.run([sys.executable, "-B", job[0].__file__, "--fixture"],
                       env=dict(env, TMPDIR=str(work)), check=True)
        root, = work.iterdir()
        total += check(root, env, *job)
    require(total == 19 and len(JOBS) == 3, "incomplete fixed replay")
    print("Checked 3 fixed client fixtures, 19 replayed modules, 21 axiom reports and 9 intended rejections")


if __name__ == "__main__":
    main()
