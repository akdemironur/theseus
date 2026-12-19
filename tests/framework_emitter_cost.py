"""Data controls only. No campaign, generated code, Lean or native commands."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import framework_emitter_cost as cost


def reject(fn, *args):
    try:
        fn(*args)
    except (ValueError, KeyError):
        return
    raise AssertionError("corrupt cost evidence accepted")


def test_catalog():
    assert cost.digest(cost.replay.MANIFEST) == cost.PIN
    assert set(cost.EXTRA) == set(cost.replay.TARGETS)
    all_roles = {word for group in [cost.replay.PROVIDER, *cost.replay.TARGETS.values()]
                 for word in group.split()}
    assert all(cost.generated_role(m) for m in all_roles)
    assert cost.generated_role("Trace") == "open_or_client"
    reject(cost.generated_role, "Unknown")
    for kind in ("launch", "framework"):
        inputs, paths = cost.catalog(Path.cwd(), kind, None)
        assert len(paths) == 16
        assert len(paths["guard"]) == len(set(paths["guard"]))
        assert "fuzz/proof_mini.py" in paths["history"]
        if kind == "framework":
            assert "fuzz/FifoContract.lean" in paths["fifo"]
            assert "Theseus/Applications/ReverseNative.lean" in paths["reverse"]
            assert "fuzz/CutMode.lean" in paths["guard"]
            pins = {key.partition("#")[0]: data["whole_sha256"] for key, data in inputs.items()}
            assert cost.catalog(Path.cwd(), kind, pins) == (inputs, paths)
            reject(cost.catalog, Path.cwd(), kind, {**pins, "fuzz/FifoContract.lean": "wrong"})
    sample = cost.measure(b'x="A B" # note\n', ".py")
    assert sample["tokens"] == 6 and sample["lines"] == 1
    assert cost.measure(b'-- note\nA /- x -/ B\n', ".lean")["tokens"] == 2


def test_files(root):
    raw = b"-- stored text\nA\n"
    modules = {}
    for folder, mod, src in [("test", "Program", raw), ("test/after", "Client", b"B\n" + raw),
                             ("new", "GuardFamily", b"C\n")]:
        (root / folder).mkdir()
        (root / folder / (mod + ".lean")).write_bytes(src)
    files = {m: dict(directory=d, source_sha256=cost.digest(root / d / f"{m}.lean"))
             for m, d in [("Client", "test/after"), ("GuardFamily", "new")]}
    record = dict(directory="test", files=files)
    keys = cost.output(root, "seed", record, "launch", modules, {})
    data = dict(family="guard", modules=keys, cpp=cost.measure(raw, ".cpp"), excluded=[])
    summary = cost.summarize([data, data], modules, {}, {"guard": []})
    assert summary["cases"] == 2 and summary["distinct_cpp"] == 1
    assert summary["uses"]["files"] == 4 and summary["generated"]["files"] == 2
    assert summary["translation_subset"]["files"] == 1 and summary["generated"]["tokens"] == 3
    reject(cost.validate, summary, dict(summary, cases=1))
    reject(cost.validate, {"count": 1}, {"count": True})
    client = root / "test/after/Client.lean"
    client.write_bytes(raw + raw)
    reject(cost.output, root, "seed", record, "launch", {}, {})
    client.write_bytes(b"B\n")
    files["Client"]["source_sha256"] = cost.digest(client)
    reject(cost.output, root, "seed", record, "launch", {}, {})
    files["Client"]["source_sha256"] = "wrong"
    client.write_bytes(raw)
    reject(cost.output, root, "seed", record, "launch", {}, {})
    cost.replay.write(root / "selection.json", dict(spec="s", structure="t"))
    key = dict(family="history", point="p")
    reject(cost.validate_prediction, root, "selected", key, {("history", "p"): ("s", "wrong")}, root)


if __name__ == "__main__":
    with patch("subprocess.Popen", side_effect=AssertionError), TemporaryDirectory() as scratch:
        test_catalog()
        test_files(Path(scratch))
    print("emitter controls passed")
