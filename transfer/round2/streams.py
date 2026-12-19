"""Select the pinned second Ephyra inputs without running the translation or proof."""
import os
from pathlib import Path
import subprocess
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FAMILIES = ("array", "dynamic", "lifetime", "paired")
LIMITS = dict(array=(1, 3, 2, 68, 31), dynamic=(1, 3, 2, 57, 31),
              lifetime=(2, 3, 2, 53, 31), paired=(1, 4, 2, 47, 31))
SEED = 83712509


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
    exe = Path(env.get("CARGO_TARGET_DIR", ROOT / "fuzz/target")).resolve() / "debug/examples/transfer2"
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
    """Write only the source requested by the typed draw."""
    item.validate(family)
    layout, boundary, condition, v, spelling = item
    a, b = f"chosen{spelling}", f"other{spelling}"
    top, low = v + 10, 1 + v % 9
    if family == "array":
        header = "band_latch.hpp"
        rows = [f"BandLatch {a};", f"{a}.submit({top});"]
        if layout:
            rows += [f"BandLatch {b};", f"{b}.submit(3);"]
        if boundary:
            rows.append(f"{a}.submit({low});")
        if condition == 1:
            rows.append(f"{a}.submit(9);")
        if boundary >= 2:
            rows.append(f"{a}.submit({top + 12});")
        if layout:
            rows.append(f"{b}.submit({top + 1});")
        if boundary in (1, 3):
            rows.append(f"{a}.submit(0);")
        if condition == 2:
            rows.append(f"{a}.submit(10);")
        rows.append(f"return {a}.current();")
    elif family == "dynamic":
        header = "dynamic.hpp"
        declarations = [f"Echo {a};", f"int {b} = {top};"]
        rows = declarations[::-1] if layout else declarations
        rows += [f"{a}.record({low});"]
        if boundary >= 2:
            rows += [f"{a}.record({top});"]
        if boundary:
            rows += [f"{a}.record({top if boundary >= 2 else low});"]
        if boundary == 3:
            rows += [f"{a}.record(0);"]
        waiting = f"{a}.waiting()"
        if condition == 1:
            rows += [f"if ({waiting}) return {b};", "return 3;"]
        else:
            if condition == 2:
                waiting = f"({waiting}) || ({waiting})"
            rows += [f"if (!({waiting})) return {b};", "return 5;"]
    elif family == "lifetime":
        header = "deposit.hpp"
        rows = [f"Deposit {a};"]
        if layout:
            rows += [f"Deposit {b};", f"{b}.submit({top});"]
        if layout != 1:
            rows.append(f"{a}.submit({low});")
        if boundary > 1:
            rows.append(f"{a}.submit({top});")
        if boundary:
            rows.append(f"{a}.submit({top if boundary == 3 else 9});")
        denial = f"{a}.unfunded()"
        if layout == 2:
            rows.append(f"{b}.submit(0);")
        if condition and layout:
            denial = f"{b}.unfunded() || {denial}"
        if condition == 2:
            rows += [f"if (!({denial})) return {top+31};", "return 8;"]
        else:
            rows += [f"if ({denial}) return 8;", f"return {top+31};"]
    else:
        header = "pricing.hpp"
        objects = [f"Deposit {b};", f"BandLatch {a};"]
        rows = objects[::-1] if layout else objects
        rows += [f"{a}.submit({top});", f"{a}.submit({low});"]
        if boundary:
            rows += [f"{b}.submit({9 if boundary == 1 else top});"]
        rows += [f"{a}.submit({top+2});"]
        if boundary >= 3:
            rows += [f"{b}.submit({top+5 if boundary == 4 else 0});"]
        test = f"{b}.unfunded()"
        if condition:
            test = f"({test}) {'&&' if condition == 1 else '||'} ({test})"
        rows += [f"if ({test}) return {a}.current();", f"{a}.submit(0);", f"return {a}.current();"]
    indent = " " * (2 + spelling % 4)
    gap = "\n" * (1 + spelling // 8)
    return f'#include "{header}"{gap}int main() {{\n' + "".join(indent + x + "\n" for x in rows) + "}\n"
