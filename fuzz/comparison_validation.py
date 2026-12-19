"""Evidence checks shared by opt-in comparison reports. Never run saved commands."""
from contextlib import contextmanager
from hashlib import sha256
import json
import os
import re
import math
from pathlib import Path

from proof_campaign import ROOT


def require(condition, why):
    if not condition:
        raise ValueError(why)


def same(actual, expected, label):
    """Compare JSON with Booleans distinct from integers."""
    if json.dumps(actual, sort_keys=True, allow_nan=False) != json.dumps(
            expected, sort_keys=True, allow_nan=False):
        raise ValueError(f"changed {label}")


def read(path):
    def unique(pairs):
        obj = {}
        for key, value in pairs:
            require(key not in obj, f"{path}: duplicate field {key}")
            obj[key] = value
        return obj

    try:
        return json.loads(Path(path).read_text(), object_pairs_hook=unique)
    except (OSError, UnicodeError, json.JSONDecodeError) as error:
        raise ValueError(f"{path}: unreadable record") from error


def observations(record, allowed, *, nodes, fuel=2000, coalesced=False):
    """The original fixed run, complete model set and four eligible native runs."""
    same(record["search_status"], 0, "model status")
    same(record["diagnostics"], "", "model diagnostics")
    same(record["coalesced"], coalesced, "coalescing")
    same(record["nodes"], nodes, "node budget")
    same(record["fuel"], fuel, "fuel budget")
    outcomes = [f"ok {z}" for z in allowed]
    require(outcomes and len(set(outcomes)) == len(outcomes), "invalid oracle")
    require(record["fixed"] in [line + "\n" for line in outcomes], "fixed execution mismatch")
    lines = record["search"].splitlines()
    require(lines[:1] == ["complete"] and sorted(lines[1:]) == sorted(outcomes),
            "incomplete or incorrect model outcomes")
    native = record["native"]
    require(isinstance(native, list) and len(native) == 4 and
            all(type(n) is int and n in allowed for n in native), "native sample count or result")


def successful_lean(folder, name, source, command, *, timeout=240):
    """Check saved evidence of a successful Lean file, not a fresh kernel replay."""
    src = Path(folder) / f"{name}.lean"
    obj = src.with_suffix(".olean")
    require(not src.is_symlink() and src.read_bytes() == source.encode(), f"{name}: changed source")
    require(obj.is_file() and not obj.is_symlink() and obj.stat().st_size > 128,
            f"{name}: missing compiled proof")
    with obj.open("rb") as stream:
        require(stream.read(5) == b"olean", f"{name}: missing Lean object header")
    same(command["status"], 0, f"{name} status")
    wall = command["wall_s"]
    require(type(wall) in (int, float) and math.isfinite(wall) and 0 < wall <= timeout,
            f"{name}: invalid timing")
    output = command["stdout"] + command["stderr"]
    require(not any(x in output for x in ("error:", "error(", "warning:", "warning(")),
            f"{name}: Lean diagnostics")
    return output


def versions(root):
    info = read(root / "versions.json")
    same(info["cli"], sha256((root / "theseus").read_bytes()).hexdigest(), "pinned CLI")
    same(info["lean_threads"], 1, "thread count")
    same(info["timeout_s"], 240, "stage timeout")
    same(info["flags"], ["-std=c++20 -O0", "-std=c++20 -O2"], "native flags")


@contextmanager
def regenerate(work, settings, draw):
    """Only the checkout CLI and generator may run, with fresh scratch space."""
    saved = {k: v for k, v in os.environ.items() if k == "THESEUS" or k.startswith("EPHYRA_")}
    try:
        for k in saved:
            del os.environ[k]
        cli = Path(saved.get("THESEUS", ROOT / ".lake/build/bin/theseus")).resolve()
        os.environ["THESEUS"] = str(cli)
        regressions = work / "regressions"
        regressions.mkdir()
        os.environ["EPHYRA_REGRESSIONS_DIR"] = str(regressions)
        if draw:
            for key, pattern in (("SEED", r"[0-9]+"), ("TESTS", r"[0-9]+"),
                                 ("REPLAY", r"[0-9]+:[0-9]+")):
                name = "EPHYRA_" + key
                if name in settings:
                    require(re.fullmatch(pattern, settings[name]), f"invalid {name}")
                    os.environ[name] = settings[name]
        yield
    finally:
        for k in list(os.environ):
            if k == "THESEUS" or k.startswith("EPHYRA_"):
                del os.environ[k]
        os.environ.update(saved)
