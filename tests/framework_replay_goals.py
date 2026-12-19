"""Require deterministic duplicate-route selection, stable siblings and source anchors."""
import json
import re
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from axiom_report import check_axioms


def check_operation(item, marker, rule, source, root):
    label = "Theseus.Framework.Automatic.Class." + rule
    target = item["goal"]
    receiver = re.search(r'id := "([^"]+)"', target)
    if (item["class"] != "precondition" or item["rule"] != label
            or item["required"] != target or f"({marker}).allowed" not in target
            or item["span"] != {"first": source, "last": source}
            or not receiver or not item["resources"].startswith(
                f'receiver "{receiver[1]}", root {root}, next slot ')
            or ", binding " not in item["resources"]):
        raise SystemExit(f"missing operation or receiver context {item}")


def verify(folder):
    source = Path("tests/framework/ReplaySiblings.lean")
    out = Path(folder) / source.with_suffix(".olean")
    out.parent.mkdir(parents=True)
    cmd = ["lake", "env", "lean", "-j1", "-DwarningAsError=true", "-o", out, source]
    proc = subprocess.run(cmd, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode:
        raise SystemExit(proc.stdout)
    if check_axioms(source.read_text(), proc.stdout, "Theseus") != 2:
        raise SystemExit("missing caller audit")
    packets = [json.loads(line) for line in proc.stdout.splitlines() if line.startswith('{"obligations":')]
    goals = [p["obligations"] for p in packets]
    ids = [[o["id"] for o in group] for group in goals]
    first, second, third = ("root.goal" + str(i) for i in (1, 2, 3))
    expected = [[first, second], [first], ["root"], [second, third, first], [third, first]]
    if ids != expected or any(p["schema"] != 1 or p["remaining"] != len(rows)
                              for p, rows in zip(packets, expected, strict=True)):
        raise SystemExit(f"unexpected replay inventory {ids}")
    if goals[1] != goals[0][:1] or goals[4] != goals[3][1:]:
        raise SystemExit("replay changed a sibling")
    check_operation(goals[0][0], "push b", "IntCall.invoke", "examples/library/list_value.cpp:6:3", 1)
    check_operation(goals[0][1], "query c", "Query.inspect", "examples/library/list_value.cpp:7:7", 1)
    owner, = goals[2]
    check_operation(owner, "get b", "Query.inspect", "examples/library/unique_value.cpp:6:7", 2)
    terminal = proc.stdout.splitlines()
    if (owner["resources"] not in terminal or "⊢ " + owner["goal"] not in terminal
            or not any(line.startswith("precondition ") and owner["rule"] in line for line in terminal)):
        raise SystemExit("incomplete human-readable report")
    if any(item["rule"] or item["resources"] for item in goals[3]):
        raise SystemExit("unrelated goals inherited an operation")
    print("Checked operation context, independent method premises, both replay orders and reserved IDs")


if __name__ == "__main__":
    with TemporaryDirectory() as output:
        verify(output)
