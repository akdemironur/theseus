"""Exercise the snapshot format without assuming the checkout's Clang version."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import library_imports as library


def reject(action, message):
    try:
        action()
    except ValueError as error:
        assert message in str(error), error
    else:
        raise AssertionError(f"expected {message}")


with TemporaryDirectory() as tmp:
    root = Path(tmp) / "Theseus"
    outputs = library.regenerate(Path(tmp), "Queue", root)

    def check(write=False):
        library.check_files(root, outputs, "Queue", write)

    check(write=True)
    check()
    data = root / "Inputs/Queue.lean"
    path = root / "Library/Queue/A.lean"
    caller = path.read_text()
    assert caller.startswith("import Theseus.Inputs.Queue\n")
    assert "Theseus.Library.Queue.library" not in caller
    assert "main" in caller and "main" not in data.read_text()
    header = (Path(tmp) / "Queue_Library.lean").read_text()
    client = (Path(tmp) / "Queue_A.lean").read_text()
    for part in ("funcs", "records"):
        changed = client.replace(f"{part} := [", f"{part} := [ ", 1)
        reject(lambda: library.share("Queue", header, changed), "definitions or layouts differ")

    changed = data.read_bytes() + b"-- local change\n"
    data.write_bytes(changed)
    reject(check, "translation differs")
    assert data.read_bytes() == changed
    path.write_text("-- handwritten\n")
    reject(lambda: check(write=True), "refusing to replace")
    assert data.read_bytes() == changed and path.read_text() == "-- handwritten\n"
    path.write_text(caller)
    check(write=True)
    (path.parent / "Extra.lean").write_text(caller)
    reject(check, "unverified translations")
