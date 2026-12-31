"""Replay copied sensor evidence in an empty working directory without CMake."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def exercise(root, exe, demo):
    report = json.loads((demo / "report.json").read_text())
    reviewed = report["reviewedLock"]
    checks = {row["status"]: row for row in report["checks"]}
    regression = json.loads((demo / "refuted.json").read_text())["regression_cpp"]
    cwd = root / "empty"
    cwd.mkdir()
    archive = root / "reviewed query.json"
    shutil.copyfile(demo / "readings.query.json", archive)
    for name in ["verified", "refuted"]:
        bundle = root / name
        shutil.copytree(demo / name, bundle)
        # Neither old object files nor a cached verdict can certify the claim.
        (bundle / "Proof.olean").write_bytes(b"invalid object")
        (bundle / "report.json").write_text('{"status":"bogus","witness":false}')

    def snapshot():
        return {p: p.read_bytes() for p in root.rglob("*") if p.is_file()}

    def replay(*args, expect, code=1):
        before = snapshot()
        run = subprocess.run([exe, "replay-query", *args, "--json"], cwd=cwd,
                             capture_output=True, text=True, timeout=420)
        assert run.stdout, run.stderr
        data = json.loads(run.stdout)
        print("replay-query", data["status"], flush=True)
        assert (run.returncode, data["status"]) == (code, expect), (args, str(data)[:2000])
        assert not any(cwd.iterdir()) and snapshot() == before
        return data

    def arguments(status):
        return ["--from-query", archive, "--expect-lock", reviewed,
                "--bundle", root / status, "--expect-bundle-lock", checks[status]["lock"]]

    for status, code in [("verified", 0), ("refuted", 1)]:
        data = replay(*arguments(status), expect=status, code=code)
        assert data["scope"] == "archived-model" and data["reviewedLock"] == reviewed
        assert all(data[k] == v for k, v in checks[status].items())
        assert data["trust"]["replay"] == "empty-kernel"
        assert data["trust"]["statement"] == data["boundary"]
        assert data["trust"]["translation"] == data["translation"]
        if status == "refuted":
            assert data["witness"] == report["witness"] and data["regression_cpp"] == regression
        else:
            assert "witness" not in data and "regression_cpp" not in data

    args = arguments("refuted")
    for i in range(0, len(args), 2):
        replay(*args[:i], *args[i + 2:], expect="invalid_input")
        replay(*args, *args[i:i + 2], expect="invalid_input")
    for i in [3, 7]:
        replay(*args[:i], "bad", *args[i + 1:], expect="invalid_input")
        replay(*args[:i], "0" * 64, *args[i + 1:], expect="stale")

    # Same spec, different reviewed digest. The refutation binds the original.
    replay("--from-query", root / "verified", "--expect-lock", checks["verified"]["lock"],
           *args[4:], expect="rejected")

    for name in ["Spec.lean", "Imported.lean", "source.json", "Proof.lean"]:
        path = root / "refuted" / name
        original = path.read_bytes()
        if name == "source.json":
            receipt = json.loads(original)
            receipt["signature"] = "other(int)"
            path.write_text(json.dumps(receipt))
        elif name == "Proof.lean":
            path.write_text("import Spec\ntheorem unrelated : True := trivial\n")
        else:
            path.write_bytes(original + b"-- changed\n")
        replay(*args, expect="rejected" if name == "Proof.lean" else "stale")
        path.write_bytes(original)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True),
                 Path(sys.argv[2]).resolve(strict=True))
