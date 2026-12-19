"""Select the pinned third Ephyra inputs without running the translation or proof."""
import os
from pathlib import Path
import subprocess
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FAMILIES = ("array", "dynamic", "lifetime", "paired")
LIMITS = dict(array=(1, 3, 2, 65, 31), dynamic=(1, 4, 2, 47, 31),
              lifetime=(1, 4, 2, 61, 31), paired=(1, 4, 2, 62, 31))
SEED = 83712517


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
    exe = Path(env.get("CARGO_TARGET_DIR", ROOT / "fuzz/target")).resolve() / "debug/examples/transfer3"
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
    item.validate(family)
    layout, variant, guard, x, style = item
    name = f"local{style}"
    a, b = f"port{style}", f"side{style}"
    if family == "array":
        header = "pair_fold.hpp"
        rows = [f"PairFold {name};"]
        if layout:
            rows = [f"PairFold {b};", *rows, f"{b}.feed(49);"]
        rows.append(f"{name}.feed({0 if variant == 0 else x+1});")
        if guard == 1:
            rows.append(f"{name}.total();")
        rows.append(f"{name}.feed({0 if variant == 1 else x+2});")
        if variant == 3:
            rows.extend([f"{name}.feed({x+9});", f"{name}.feed(0);"])
        if guard == 2:
            rows.append(f"{b if layout else name}.total();")
        rows.append(f"return {name}.total();")
    elif family == "dynamic":
        header = "gauge.hpp"
        rows = [f"Gauge {name};"]
        lo, hi = x + 1, x + 50
        first, other = (hi, lo) if layout else (lo, hi)
        rows.append(f"{name}.mark({first});")
        if variant == 0:
            rows.append(f"{name}.mark(0);")
        elif variant == 2:
            rows.append(f"{name}.mark({50 if layout else 49});")
        elif variant >= 3:
            rows.append(f"{name}.mark({other});")
            if variant == 4:
                rows.append(f"{name}.mark({first});")
        read = f"{name}.covered()"
        test = [read, f"!{read}", f"{read} && {read}"][guard]
        rows.extend([f"if ({test}) return {hi};", f"return {lo};"])
    else:
        paired = family == "paired"
        header = "relay.hpp" if paired else "interlock.hpp"
        ports = [f"Interlock {a};", f"Interlock {b};"]
        rows = ports[::-1] if layout else ports[:]
        if paired:
            rows.insert(1, f"PairFold {name};")
            rows.append(f"{name}.feed({x+7});")
        # Exactly one, two, or zero viable channels. Conflicts revoke both claims.
        rows.append(f"{a}.request({x});")
        if variant in (0, 2, 4):
            rows.append(f"{a}.request({x+1});")
        if variant >= 2:
            rows.append(f"{b}.request({x+2});")
        if variant == 4:
            rows.append(f"{a}.request({x+3});")
        left, right = f"{a}.active()", f"{b}.active()"
        if paired:
            rows.append(f"{name}.feed({x+11});")
            head = [f"{left} && {right}", f"{right} && {left}", f"!(!{left} || !{right})"][guard]
            rows.extend([f"if ({head}) return {name}.total();", f"{name}.feed({x+3});",
                         f"{name}.feed(0);", f"if ({left} || {right}) return {name}.total();", "return 0;"])
        else:
            test = [left, f"{left} && {right}", f"!{left} || {right}"][guard]
            rows.extend([f"if ({test}) return {x+10};", f"return {x+20};"])
    gap = "\n" * (1 + style // 8)
    pad = " " * (1 + style % 5)
    lines = "".join(pad + row + "\n" for row in rows)
    return f'#include "{header}"{gap}int main() {{\n{lines}}}\n'
