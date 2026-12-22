"""Destructive examples are in memory only. Use the completed composed check output."""
from copy import deepcopy
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import contexts as c


def refuse(reason, fn, *args):
    try:
        fn(*args)
    except ValueError as error:
        c.require(str(error).startswith(reason), "wrong rejection " + str(error))
        return
    raise ValueError("accepted " + reason)


def controls(left, right):
    tag, local, direct, closure, roots = left
    a, b = c.read(*left), c.read(*right)
    results = c.compare(a, b)
    refuse("invalid inventory", c.read, tag, local, direct + direct, closure, roots)
    refuse("local roster", c.read, tag, local, direct.partition("\n")[2], closure, roots)
    refuse("wrong local", c.read, tag, local, direct.replace(str(local), str(right[1])), closure, roots)
    without = "\n".join(s for s in closure.splitlines() if not s.startswith("Install\t"))
    refuse("missing local", c.read, tag, local, direct, without, roots)
    without = "\n".join(s for s in closure.splitlines() if not s.startswith("Theseus.Declarations\t"))
    refuse("unknown direct", c.read, tag, local, direct, without, roots)
    other = deepcopy(b)
    del other[1]["Init"]
    refuse("different external", c.compare, a, other)
    cycle = deepcopy(a[0])
    cycle["edges"]["Charge"].append("Install")
    refuse("import cycle", c.identify, cycle, a[1])
    changed = deepcopy(a[0])
    changed["edges"]["Install"].reverse()
    before = c.identify(a[0], a[1])
    after = c.identify(changed, a[1])
    refuse("different dependency", c.require_scope, before["Install"], after["Install"])
    c.require_scope(before["Charge"], after["Charge"])
    print("Eight mutations rejected. Cross-executable scopes rejected for", *results["rejected"])


if __name__ == "__main__":
    out, = sys.argv[1:]
    controls(c.capture(Path(out), "Credit"), c.capture(Path(out), "Empty"))
