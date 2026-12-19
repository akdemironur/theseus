"""Check the imported protected cell, primitive boundary and native runtime."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


cli = os.environ.get("THESEUS", ".lake/build/bin/theseus")
base = Path("examples/library")
target = Path("Theseus/Library/Concurrent/CellProgram.lean")
symbols = ("_Z10lock_mutexv", "_Z12unlock_mutexv", "_Z11start_firstRi",
           "_Z12start_secondRi", "_Z10join_firstv", "_Z11join_secondv")


def command(folder, output):
    return [cli, "import", folder / "cell.cpp", output,
            "--name", "Theseus.Library.Concurrent.Cell.program", "--link", folder / "cell.hpp",
            *(arg for name in symbols for arg in ("--external", name))]


subprocess.run([cli, "import", base / "cell.hpp", target.with_name("CellLibrary.lean"),
                "--name", "Theseus.Library.Concurrent.Cell.library", "--library"], check=True)
subprocess.run(command(base, target), check=True)
with tempfile.TemporaryDirectory() as tmp:
    folder = Path(tmp)
    header = folder / "cell.hpp"
    source = folder / "cell.cpp"
    saved = folder / "Cell.lean"
    for file in (header, source):
        shutil.copy(base / file.name, file)
    args = command(folder, saved)
    subprocess.run([*args, "--write"], check=True)
    subprocess.run(args, check=True)
    original = saved.read_bytes()
    # Only the intact guarded program runs. A change to either the scalar
    # update or the scope of its lock must invalidate the saved translation.
    for file, old, new in [(header, "++value", "value = 1"),
                           (source, "Guard lock;", "{ Guard lock; }")]:
        text = file.read_text()
        assert text.count(old) == 1
        file.write_text(text.replace(old, new))
        result = subprocess.run(args, text=True, capture_output=True)
        assert result.returncode == 1 and "stale translation" in result.stderr, result
        assert saved.read_bytes() == original
        file.write_text(text)
    # Successful start, lock, unlock and join. Both workers access the single
    # initialized int only inside the shared mutex, while main waits for both
    # joins before reading it. The sum stays within exit-status range.
    for n in (0, 253):
        source.write_text((base / "cell.cpp").read_text().replace("value = 0;", f"value = {n};"))
        for compiler in ("g++", "clang++-22"):
            for opt in ("-O0", "-O2"):
                binary = folder / "cell"
                subprocess.run([compiler, "-std=c++20", "-pthread", opt, source,
                                base / "cell_runtime.cpp", "-o", binary], check=True)
                result = subprocess.run([binary], timeout=10)
                assert result.returncode == n + 2, (compiler, opt, n, result)
