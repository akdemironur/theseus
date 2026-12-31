"""Infer, prove and challenge the installed adjustments example."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def exercise(app, sdk):
    exe = sdk / "bin/theseus"
    shutil.copytree(sdk / "examples/terminal/adjustments", app)
    source = app / "adjustments.cpp"
    original = source.read_text()
    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    env = dict(os.environ, PATH=f"{Path(compiler).parent}{os.pathsep}{os.environ['PATH']}")

    def cli(*args, expect, code=0):
        run = subprocess.run([exe, *args, "--json"], cwd=app, env=env, capture_output=True,
                             text=True, timeout=420)
        assert run.stdout, (args, run.stderr)
        result = json.loads(run.stdout)
        print(*args, result["status"], flush=True)
        assert (run.returncode, result["status"]) == (code, expect), str(result)[:2500]
        return result

    choice = cli("spec", "--infer-sum", "[5]", "--examples", "cases.json", expect="suggestions")
    assert choice["decision"] == "unique" and choice["considered"] == 78
    assert choice["arguments"] == ["--sum-where", '[["<=",5],[">=","key"]]', "--examples", "cases.json"]
    assert not (app / ".theseus").exists() and not (app / "verification").exists()

    subprocess.run(["cmake", "-S", ".", "-B", "build", "-G", "Ninja",
                    f"-DCMAKE_CXX_COMPILER={compiler}"], cwd=app, env=env, check=True)
    subprocess.run(["cmake", "--build", "build"], cwd=app, env=env, check=True)
    target = ["--target", "adjustments"]
    start = cli("start", *target, "--function", "adjustment_total", *choice["arguments"], expect="generated")
    assert start["contract"]["name"] == "sum-where"
    assert start["contract"]["objective"] == choice["objective"]
    assert start["contract"]["domain"] == choice["domain"]
    cli("check", *target, expect="checked")
    digest = cli("lock", *target, expect="locked")["lock"]
    approved = [*target, "--expect-lock", digest]
    trusted = cli("trust", *approved, expect="verified")
    assert trusted["lock"] == digest and trusted["trust"]["replay"] == "empty-kernel"
    assert source.read_text() == original and original.count("<= 5") == 1

    source.write_text(original.replace("<= 5", "< 5"))
    result = cli("check-change", *approved, "--from-examples", expect="refuted", code=1)
    assert result["reviewedLock"] == digest != result["lock"]
    assert result["trust"]["replay"] == "empty-kernel" and result["origin"]["sample"] == 1
    assert result["witness"] == dict(xs=[5], key=4, expected=5, observed=0)


if __name__ == "__main__":
    path = Path(sys.argv[1]).resolve(strict=True)
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve() / "adjustments", path if path.is_dir() else path.parents[1])
