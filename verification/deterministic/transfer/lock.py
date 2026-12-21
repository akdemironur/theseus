"""Check the public part of a transfer lock against the current B1 Git plan."""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import b1_snapshot as snapshot
sys.path.insert(0, str(HERE))
import selection

SCHEMA = "theseus.transfer.git-lock/1"
TRANSFER = "verification/deterministic/transfer/"
MATRIX = "verification/deterministic/matrix/plan.json"
PANEL = "verification/deterministic/panel/direct-v1.json"
BRANCHES = ("engine", "fallback")
MINIMUM = {
    "procedure": {TRANSFER + "selection.py"},
    "classes": {MATRIX},
    "limits": {PANEL},
    "dependencies": {"lean-toolchain", "lakefile.toml", "lake-manifest.json"},
    "measurement": {PANEL, "scripts/framework_measure.py"},
    "engine": {snapshot.VERSION},
    "fallback": {snapshot.VERSION},
}
require = selection.require


def revision(plan):
    """Bind the exact output bytes of b1_snapshot.py plan, including its newline."""
    require(plan["schema"] == snapshot.SCHEMA and plan["kind"] == "git-objects", "Git plan")
    require(plan["checks"]["publicPolicies"] == {MATRIX: selection.MATRIX, PANEL: selection.PANEL}
            and plan["checks"]["publicClient"] == selection.SCRIPT, "selection pins")
    source = plan["source"]
    return dict(commit=source["commit"], tree=source["tree"], sourceSha256=plan["sourceSha256"],
                planSha256=sha256(snapshot.encoded(plan)).hexdigest())


def readers(files):
    """Check the three trusted readers themselves, never a reviewer-supplied disk path."""
    for name, loaded in [(snapshot.SELF, snapshot.__file__),
                         (TRANSFER + "selection.py", selection.__file__),
                         (TRANSFER + "lock.py", __file__)]:
        path = snapshot.ROOT / name
        require(name in files and Path(loaded).absolute() == path == path.resolve(), "reader path")
        data, _ = snapshot.regular(path, files[name]["bytes"])
        require(sha256(data).hexdigest() == files[name]["sha256"], "reader bytes")


def material(role, groups, files):
    """Resolve exact names in the Git map only. Preserve which group each file serves."""
    selection.exact(groups, "files options evidence" if role in BRANCHES else "files", role)
    bound = {}
    for group, names in groups.items():
        require(type(names) is list and 0 < len(names) <= len(files)
                and all(type(p) is str and p in files and files[p]["bytes"] > 0 for p in names)
                and names == sorted(set(names)), role + " " + group)
        bound[group] = {name: files[name] for name in names}
    require(MINIMUM.get(role, set()) <= bound["files"].keys(), role + " missing public roots")
    return bound


def check(review, lock_sha256):
    """The reviewer must retain digest(policy['lock']) independently of this input."""
    selection.pin(lock_sha256)
    selection.exact(review, "schema revision roles lock", "review")
    require(review["schema"] == SCHEMA, "lock version")
    selection.exact(review["roles"], selection.LOCK, "roles")
    selection.hashes(review["lock"], selection.LOCK)
    require(selection.digest(review["lock"]) == lock_sha256, "policy lock")
    plan = snapshot.roster(False)
    rev = revision(plan)
    require(review["revision"] == rev, "revision")
    files = plan["source"]["files"]
    readers(files)
    branches = {}
    for role in selection.LOCK.split():
        inputs = material(role, review["roles"][role], files)
        payload = dict(schema=SCHEMA, revision=rev, role=role, inputs=inputs)
        require(selection.digest(payload) == review["lock"][role], role + " commitment")
        if role in BRANCHES:
            # Renaming or duplicating a file cannot establish distinct
            # implementations or options. The commitments still bind paths.
            branches[role] = tuple({entry["sha256"] for entry in inputs[group].values()}
                                   for group in ("files", "options"))
    require(branches["engine"] != branches["fallback"], "indistinguishable branch inputs")
    return dict(schema=SCHEMA, revision=rev, lockSha256=lock_sha256, roles=len(review["lock"]),
                transferCredit=0)


def main():
    require(sys.flags.isolated and sys.dont_write_bytecode, "use python3 -IB")
    require(Path.cwd() == snapshot.ROOT and Path(__file__).absolute() == snapshot.ROOT / TRANSFER / "lock.py",
            "run at the project root")
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("review", type=Path)
    parser.add_argument("--lock-sha256", required=True)
    args = parser.parse_args()
    path = args.review
    require(path.is_absolute() and path == path.resolve() and not path.is_relative_to(snapshot.ROOT)
            and path.lstat().st_nlink == 1, "direct external review required")
    sys.stdout.buffer.write(snapshot.encoded(check(selection.read(path), args.lock_sha256)))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as exc:
        sys.exit(f"Public lock check failed: {exc}")
