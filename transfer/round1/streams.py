"""Select the pinned first Ephyra inputs without running the translation or proof."""
import os
from pathlib import Path
import subprocess
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FAMILIES = ("record", "lag", "ticket", "paired")
LIMITS = dict(record=(1, 3, 1, 65, 31), lag=(1, 2, 2, 59, 31),
              ticket=(2, 2, 1, 53, 31), paired=(1, 3, 2, 47, 31))
SEED = 83712503


class Draw(NamedTuple):
    layout: int
    boundary: int
    condition: int
    value: int
    spelling: int

    def validate(self, family):
        if not all(type(x) is int and 0 <= x <= hi for x, hi in zip(self, LIMITS[family], strict=True)):
            raise ValueError("ineligible tuple")


def streams(family, action, *args, **settings):
    env = {k: v for k, v in os.environ.items() if not k.startswith("EPHYRA_")}
    env.update({f"EPHYRA_{k}": str(v) for k, v in settings.items()})
    exe = Path(env.get("CARGO_TARGET_DIR", ROOT / "fuzz/target")).resolve() / "debug/examples/transfer"
    lines = subprocess.check_output([exe, family, action, *map(str, args)], cwd=ROOT, text=True,
                                    env=env, timeout=60).splitlines()
    return [Draw(*map(int, line.split())) for line in lines]


def select():
    rows = []
    for family in FAMILIES:
        draws = streams(family, "draw", SEED=SEED, TESTS=6)
        points = [(f"{SEED}:{i}", x) for i, x in zip(range(6), draws, strict=True)]
        points.extend([("edge-low", Draw(0, 0, 0, 0, 0)), ("edge-high", Draw(*LIMITS[family]))])
        for point, item in points:
            item.validate(family)
            rows.append(dict(family=family, point=point, draw=list(item)))
    return rows


def render(family, item):
    """Render C++ only. No result or allocation prediction enters the generator."""
    item.validate(family)
    layout, boundary, condition, value, spelling = item
    a, b = f"left{spelling}", f"right{spelling}"
    n = value + 1
    if family == "record":
        header = "record_pair.hpp"
        lines = [f"RecordPair {a};", f"{a}.offer({n});"]
        if layout:
            lines += [f"RecordPair {b};", f"{b}.offer({n+19});"]
        if boundary:
            lines += [f"{a}.offer({(0, n, n-1, n+3)[boundary]});"]
        if layout:
            lines += [f"{b}.offer({n+25});"]
        if condition:
            lines += [f"{a}.offer({n+3});"]
        lines += [f"return {a}.prior();"]
    elif family == "lag":
        header = "lag.hpp"
        local = f"int mark{spelling} = {n+20};"
        obj = f"Lag {a};"
        lines = [obj, local] if layout else [local, obj]
        lines += [f"{a}.sample({n});"]
        if condition == 1:
            lines += [f"if ({a}.ready()) return 239;"]
        if boundary:
            lines += [f"{a}.sample({n+1});"]
        if boundary == 2:
            lines += [f"{a}.sample({n});"]
        ready = f"{a}.ready()"
        if condition == 2:
            ready = f"({ready}) && ({ready})"
        lines += [f"if ({ready}) return mark{spelling};", "return 7;"]
    elif family == "ticket":
        header = "ticket.hpp"
        lines = [f"Ticket {a};"]
        if layout:
            lines += [f"Ticket {b};", f"{b}.exchange({n+15});"]
        if layout != 2:
            lines += [f"{a}.exchange({n});"]
        if boundary:
            lines += [f"{a}.exchange(0);"]
        if boundary == 2:
            lines += [f"{a}.exchange({n+4});"]
        if condition and layout:
            lines += [f"if ({b}.vacant()) return 239;"]
        vacant = f"{a}.vacant()"
        if condition:
            vacant = f"({vacant}) || ({vacant})"
        lines += [f"if ({vacant}) return 31;", f"return {n+40};"]
    else:
        header = "window.hpp"
        objects = [f"Lag {a};", f"Ticket {b};"]
        lines = objects[::-1] if layout else objects
        lines += [f"{a}.sample({n});"]
        if boundary != 1:
            lines += [f"{b}.exchange({n+2});"]
        if boundary:
            lines += [f"{a}.sample({n+3});"]
        if boundary == 3:
            lines += [f"{a}.sample({n+4});"]
        denied = [f"!{a}.ready()", f"{b}.vacant()"]
        if condition == 1:
            denied.reverse()
        if condition == 2:
            lines += [f"if ({cond}) return 13;" for cond in denied]
        else:
            lines += [f"if ({' || '.join(denied)}) return 13;"]
        lines += [f"{b}.exchange(0);",
                  f"if ({b}.vacant() && {a}.ready()) return {n+80};", "return 239;"]
    pad = " " * (1 + spelling % 4)
    gap = "\n" * (1 + spelling // 8)
    return f'#include "{header}"{gap}int main() {{\n' + "".join(pad + x + "\n" for x in lines) + "}\n"
