"""Keep a named Lean session live while a second target is registered."""
from contextlib import contextmanager
import json
import os
from pathlib import Path
import select
import shutil
import subprocess
import sys
import tempfile


def exercise(exe, app):
    source = app / "search.cpp"
    fixture = Path(__file__).resolve().parents[2] / "examples/terminal/search/search.cpp"
    shutil.copyfile(fixture, source)
    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    # Two pins with the same declarations and bodies. Changing only the
    # compiler arguments must still invalidate the selected target.
    (app / "compile_commands.json").write_text(json.dumps([
        {"directory": str(app), "file": str(source),
         "arguments": [compiler, "-std=c++20", f"-DCHOICE={n}", "-c", str(source)]}
        for n in (1, 2)
    ]))

    def response(text, request, expected):
        assert text, (request, "missing response")
        data = json.loads(text)
        assert data["schema"] == "theseus.project/v1"
        print(request, data["status"], flush=True)
        assert data["status"] == expected, (request, str(data)[:1500])
        return data

    def cli(*args, expect, code=0):
        run = subprocess.run([exe, *args, "--json"], cwd=app, text=True,
                             capture_output=True, timeout=360)
        assert run.returncode == code, (args, run.stdout[:1500], run.stderr)
        return response(run.stdout, args, expect)

    @contextmanager
    def session(*args):
        with subprocess.Popen([exe, "session", *args], cwd=app, text=True,
                              stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
            def send(op, expect):
                proc.stdin.write(json.dumps({"op": op}) + "\n")
                proc.stdin.flush()
                assert select.select([proc.stdout], [], [], 300)[0], f"{op} stalled"
                return response(proc.stdout.readline(), op, expect)

            try:
                yield send
                send("close", "closed")
                assert proc.wait(timeout=30) == 0
            finally:
                if proc.poll() is None:
                    # EOF lets the CLI shut down its private Lean server on failure.
                    try:
                        proc.communicate(timeout=10)
                    except subprocess.TimeoutExpired:
                        proc.kill()

    target = ["--target", "count"]
    other = ["--target", "bounds"]
    cli("start", *target, "--entry", "0", "--function", "count_equal",
        "--contract", "count-equal", expect="generated")
    baseline = cli("check", *target, expect="checked")

    def same(report):
        for field in ("target", "entry", "signature", "translation", "snapshot"):
            assert report[field] == baseline[field], (field, report[field], baseline[field])

    with session(*target) as send:
        same(send("state", "checked"))
        cli("start", *other, "--entry", "1", "--function", "lower_bound",
            "--contract", "lower-bound", expect="generated")
        same(send("state", "checked"))
        same(cli("check", *target, expect="checked"))
        same(send("reload", "checked"))

        # Reselecting another declaration on the same pin is stale.
        cli("inspect", *target, "--function", "lower_bound", expect="selected")
        send("state", "stale")
        cli("check", *target, expect="stale", code=1)
        cli("inspect", *target, "--function", "count_equal", expect="selected")
        same(send("state", "checked"))

        # Rebind only the pin, leaving the selected declaration untouched.
        cli("init", *target, "--entry", "1", expect="initialized")
        send("state", "stale")
        cli("check", *target, expect="stale", code=1)
        cli("init", *target, "--entry", "0", expect="initialized")
        same(send("state", "checked"))

    # An implicit session depends on the active target. Reselecting the
    # existing sibling changes only the active name.
    with session() as send:
        assert send("state", "checked")["target"] == "count"
        cli("inspect", *other, "--function", "lower_bound", expect="selected")
        send("state", "stale")

        # Reload must not silently convert an implicit session to a named one.
        cli("inspect", *target, "--function", "count_equal", expect="selected")
        assert send("reload", "checked")["target"] == "count"
        cli("inspect", *other, "--function", "lower_bound", expect="selected")
        send("state", "stale")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="theseus-parallel-") as directory:
        exercise(Path(sys.argv[1]).resolve(strict=True), Path(directory).resolve())
