"""Check task graphs at handoff, before any answer or composition exists."""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "examples/pilots"))
from run import CASES, Project, prepare


def exercise(exe, work):
    target = "dutch_flag"
    app = prepare(target, work)
    project = Project(exe.parents[1], app, target)
    project.select(*CASES[target][:2])
    project.statement(target)
    case = project.case
    (case / "Proof.lean").unlink()
    tasks, lock = case / "tasks.json", case / "contract.lock.json"
    graph = json.loads(tasks.read_text())
    live = ["--target", target]

    def expect(status, *args, reason=""):
        run = subprocess.run([exe, *args, "--json"], cwd=app, text=True,
                             capture_output=True, timeout=360)
        reply = json.loads(run.stdout)
        assert reply["status"] == status, (args, run.stdout[:600])
        assert run.returncode == (0 if status == "reviewed" else 1)
        assert reason in reply.get("message", ""), reply
        if status == "reviewed":
            assert reply["tasks"] == graph and reply["review"] == "statement-only"

    cycle, missing, conflict = (deepcopy(graph) for _ in range(3))
    cycle["tasks"]["Exchange"]["needs"] = ["Exchange"]
    missing["tasks"]["Preserve"]["needs"] = ["Absent"]
    for task in conflict["tasks"].values():
        task["exclusive"] = ["array"]
    invalid = [(cycle, "Circular justification"), (missing, "missing lemma App.Absent"),
               (conflict, "both claim exclusive array"), (None, "")]
    for bad, reason in invalid:
        tasks.write_text(json.dumps(bad))
        expect("invalid_input", "lock", *live, reason=reason)
        assert not lock.exists()

    tasks.write_text(json.dumps(graph))
    digest = project.lock()
    pinned = lock.read_bytes()
    archive = shutil.copytree(case, work / "archive")
    for flags in (live, ["--bundle", archive]):
        expect("reviewed", "review", *flags, "--expect-lock", digest)

    # A stale input fails agreement before a graph error is reported.
    tasks.write_text(json.dumps(cycle))
    expect("stale", "review", *live, "--expect-lock", digest)
    assert lock.read_bytes() == pinned

    # Simulate older bundles which locked invalid graphs. Each test fixture
    # is self-consistent, so rejection must come from manifest validation.
    for bad, reason in invalid:
        item = json.loads(pinned)
        item["tasks"] = bad
        raw = json.dumps(item, sort_keys=True, ensure_ascii=False, separators=(",", ":"))
        fixture = sha256(raw.encode()).hexdigest()
        for folder, flags in ((case, live), (archive, ["--bundle", archive])):
            (folder / "tasks.json").write_text(json.dumps(bad))
            (folder / "contract.lock.json").write_text(raw)
            expect("invalid_input", "review", *flags, "--expect-lock", fixture, reason=reason)
    expect("stale", "review", "--bundle", archive, "--expect-lock", digest)


if __name__ == "__main__":
    with TemporaryDirectory() as root:
        exercise(Path(sys.argv[1]).resolve(strict=True), Path(root).resolve())
