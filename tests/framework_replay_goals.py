"""Require deterministic duplicate-route selection, stable siblings and source anchors."""
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from axiom_report import check_axioms


def verify(folder):
    source = Path("tests/framework/ReplaySiblings.lean")
    out = Path(folder) / source.with_suffix(".olean")
    out.parent.mkdir(parents=True)
    cmd = ["lake", "env", "lean", "-j1", "-DwarningAsError=true", "-o", out, source]
    proc = subprocess.run(cmd, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode:
        raise SystemExit(proc.stdout)
    if check_axioms(source.read_text(), proc.stdout, "Theseus") != 1:
        raise SystemExit("missing caller audit")
    packets = [json.loads(line) for line in proc.stdout.splitlines() if line.startswith('{"obligations":')]
    goals = [p["obligations"] for p in packets]
    ids = [[o["id"] for o in group] for group in goals]
    first, second, third = ("root.goal" + str(i) for i in (1, 2, 3))
    expected = [[first, second], [first], [second, third, first], [third, first]]
    if ids != expected or any(p["schema"] != 1 or p["remaining"] != len(rows)
                              for p, rows in zip(packets, expected, strict=True)):
        raise SystemExit(f"unexpected replay inventory {ids}")
    if goals[1] != goals[0][:1] or goals[3] != goals[2][1:]:
        raise SystemExit("replay changed a sibling")
    for item, marker in zip(goals[0], ("push b", "query c"), strict=True):
        span = item["span"]
        if (not span["first"].startswith("examples/library/list_value.cpp:")
                or span["last"] != span["first"] or marker not in item["goal"]):
            raise SystemExit(f"missing source or law {item}")
    if goals[0][0]["span"] == goals[0][1]["span"]:
        raise SystemExit("caller sites merged")
    print("Checked independent method premises, both replay orders and reserved IDs")


if __name__ == "__main__":
    with TemporaryDirectory() as output:
        verify(output)
