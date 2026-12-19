"""The import-only primitive boundary leaves sequential linkage closed."""
from pathlib import Path
import os
import shutil
import subprocess
import tempfile

cli = os.environ.get("THESEUS", ".lake/build/bin/theseus")
src = Path("examples/library/parallel.cpp")
dest = Path("Theseus/Library/Concurrent/Program.lean")
symbols = "_Z10lock_mutexv _Z12unlock_mutexv _Z11start_firstR8IntQueueRi _Z12start_secondR8IntQueueRi _Z10join_firstv _Z11join_secondv".split()


def command(source, target, names):
    return ["import", source, target, "--name", "Theseus.Library.Concurrent.program",
            "--link", source.with_name("queue.hpp"),
            *(arg for name in names for arg in ("--external", name))]


def reject(args, message, status=1):
    result = subprocess.run([cli, *args], capture_output=True, text=True)
    assert result.returncode == status and message in (result.stderr if status == 1 else result.stdout), result


saved = dest.read_bytes()
subprocess.run([cli, *command(src, dest, symbols)], check=True)
code = saved.decode()
for name in symbols:
    assert f'--external {name}' in code and f'"{name}"' in code
    assert f'name := "{name}"' not in code
reject(command(src, dest, []), "no definition of 'lock_mutex'")
reject(["--link", src.with_name("queue.hpp"), src], "no definition of 'lock_mutex'", status=2)
reject(command(src, dest, symbols[1:]), "no definition of 'lock_mutex'")
reject(command(src, dest, symbols + [symbols[1]]), "Duplicate external symbol")
reject(command(src, dest, ["_Z5wrongv", *symbols[1:]]), "Expected one client declaration")
reject(command(src, dest, symbols[::-1]), "stale translation")
assert dest.read_bytes() == saved

with tempfile.TemporaryDirectory() as name:
    base = Path(name)
    source = base / src.name
    target = base / "Checked.lean"
    shutil.copy(src.with_name("queue.hpp"), base)
    args = command(source, target, symbols)
    original = src.read_text()
    source.write_text(original)
    subprocess.run([cli, *args, "--write"], check=True)
    subprocess.run([cli, *args], check=True)
    before = target.read_bytes()
    for change in ("void lock_mutex();", "extern int lock_mutex();", "extern void lock_mutex() {}"):
        source.write_text(original.replace("extern void lock_mutex();", change))
        reject(args, "expected a used external void declaration")
    source.write_text(original.replace("start_first(IntQueue& q, int& out)",
                                       "start_first(IntQueue& q, int out)"))
    reject(command(source, target, [s.replace("QueueRi", "Queuei") if "start_first" in s else s
                                   for s in symbols]), "expected a used external void declaration")
    source.write_text(original.replace("start_second(q, other)", "start_second(q, out)"))
    reject(args, "stale translation")
    assert target.read_bytes() == before
