"""Validate retained scalar campaign evidence against a regenerated selection."""
from argparse import ArgumentParser
from collections import Counter
from dataclasses import asdict
import json
import math
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import scalar_comparison as driver
from comparison_cases import DENOMINATORS, frozen, spec_hash
from comparison_validation import (observations, read, regenerate, require, same,
                                   successful_lean, versions)
from proof_campaign import draws, screen, translate
from source_views import check_axioms, digest
from framework_measure import explicit_invocation


def selection(summary):
    mode = summary["selection"]
    require(type(mode["draw"]) is bool and type(mode["frozen"]) is bool and
            mode["draw"] != mode["frozen"], "invalid sample mode")
    families = list(driver.FAMILIES) if mode["family"] is None else mode["family"]
    require(isinstance(families, list) and families and len(families) == len(set(families)) and
            set(families) <= set(driver.FAMILIES), "invalid families")
    point = mode["point"]
    require(point is None or (mode["frozen"] and isinstance(point, str) and point), "bad replay key")
    plan = []
    for name in families:
        if mode["frozen"]:
            batch = frozen(name, point)
            same(len(batch), 1 if point else DENOMINATORS[name], f"{name} denominator")
            plan.extend(batch)
        else:
            plan.extend((c, key) for _, key, c in draws(name))
    require(plan, "empty comparison")
    same(summary["planned"], [(asdict(c), key) for c, key in plan], "frozen selection or draw order")
    same(summary["passed"], len(plan), "passed count")
    same(summary["failures"], [], "campaign failure list")
    return plan


def check_module(folder, result, name, text):
    command = result["commands"][name]
    args = command["cmd"]
    original = Path(args[-1]).parent
    require(original.is_absolute() and original.name == folder.name, f"{name}: stale stage path")
    same(args, ["lean", "-j1", "-DmaxHeartbeats=4000000", "-DmaxRecDepth=32768", "-R", str(original),
                "-o", str(original / f"{name}.olean"), str(original / f"{name}.lean")],
         f"{name} invocation")
    output = successful_lean(folder, name, text, command)
    same(command["stderr"], "", f"{name} stderr")
    if name != "Audit":
        screen(text)
        same(output, "", f"{name} output")
        return 0
    expected = re.findall(r"^#print axioms (\S+)", text, re.M)
    found = re.findall(r"^'Campaign\.(\w+)' ", output, re.M)
    same(found, expected, "printed audit roots")
    require(len(found) == len(set(found)), "duplicate audit root")
    n = check_axioms(text, output, "Campaign")
    same(n, len(expected), "audited arity")
    return n


def row(folder, c, point, draw, program):
    cpp = c.render("source")
    require((folder / "case.cpp").read_bytes() == cpp.encode(), "changed native source")
    result = read(folder / "result.json")
    entries = driver.counted(c) if c.family == "loop" else driver.scalar(c)
    spec = c.spec()
    initial = dict(case=asdict(c), point=point, stage="prediction", controls=[], assisted_body=False,
                   automatic_body=False, automatic_client=False,
                   body_class="annotated" if c.family == "loop" else "specification-only",
                   spec=spec, source_sha256=digest(cpp), spec_sha256=spec_hash(spec),
                   structure_sha256=digest(c.structure()), body_sha256=digest(entries["Body"]),
                   client_sha256=digest(entries["Caller"]))
    same(read(folder / "input.json"), initial, "source or specification manifest")
    negative = draw or point.endswith(":0")
    probes = c.render("controls") if negative else {}
    stale = ["stale_source", "edited_id"] if negative and c.family == "reference" else []
    proofs = {"Caller": "caller", "Body": "implementation"}
    if c.family == "loop":
        proofs["Increment"] = "increment"
    same(sorted(entries), sorted(proofs), "open task arity")
    for name, theorem in proofs.items():
        require(explicit_invocation(entries[name], theorem, "client" if name == "Caller" else "body"),
                f"{name}: assisted proof")
    expected = dict(initial, controls=stale + list(probes), stage="pass", automatic_body=True,
                    automatic_client=True, program_sha256=digest(program),
                    first=dict.fromkeys(proofs.values(), True))
    for k, value in expected.items():
        same(result[k], value, k)
    require("error" not in result, "row reported an error")
    observations(result, spec["allowed"], nodes=500000)
    modules = dict(entries, Program=program, Facts=driver.facts(c), Link=driver.link(c),
                   Witness=driver.witness(c), Audit=driver.audit(c, probes))
    same(result["modules"], {mod: digest(src) for mod, src in modules.items()}, "module digest")
    same(sorted(result["commands"]), sorted(modules), "Lean stage arity")
    same(sorted(f.stem for f in folder.glob("*.lean")), sorted(modules), "source file set")
    same(sorted(f.stem for f in folder.glob("*.olean")), sorted(modules), "object file set")
    count = sum(check_module(folder, result, mod, code) for mod, code in modules.items())
    same(result["audited"], count, "reported audit count")
    total = result["elapsed"]
    require(type(total) in (int, float) and math.isfinite(total) and
            total >= sum(cmd["wall_s"] for cmd in result["commands"].values()), "invalid elapsed time")
    return dict(family=c.family, point=point, source_sha256=initial["source_sha256"],
                spec_sha256=initial["spec_sha256"], structure_sha256=initial["structure_sha256"],
                controls=expected["controls"], audited=count, first=expected["first"],
                body_class=initial["body_class"], elapsed=total)


def validate(directory):
    """Rebuild selection and translations and validate every selected positive and paired control."""
    root = Path(directory).resolve()
    where = root
    try:
        summary = read(root / "summary.json")
        same(summary["source"], digest(Path(driver.__file__).read_text()), "driver version")
        versions(root)
        draw = summary["selection"]["draw"]
        with TemporaryDirectory() as tmp:
            work = Path(tmp)
            with regenerate(work, summary["settings"], draw):
                plan = selection(summary)
                names = [f"{idx:03d}-{c.family}" for idx, (c, _) in enumerate(plan)]
                found = [p.name for p in root.iterdir() if p.is_dir() and p.name != "regressions"]
                same(sorted(found), sorted(names), "case directories")
                rows = []
                for name, (c, key) in zip(names, plan, strict=True):
                    where = root / name
                    require(not where.is_symlink(), "linked comparison folder")
                    scratch = work / name
                    scratch.mkdir()
                    (scratch / "case.cpp").write_text(c.render("source"))
                    stale = (draw or key.endswith(":0")) and c.family == "reference"
                    program = translate(scratch, stale)
                    item = row(where, c, key, draw, program)
                    replay = draw and "EPHYRA_REPLAY" in summary["settings"] and (
                        not rows or rows[-1]["family"] != c.family)
                    item["origin"] = "replay" if replay else "edge" if key.startswith("edge-") else "draw"
                    rows.append(item)
        families = Counter(r["family"] for r in rows)
        complete = not draw and families == {f: DENOMINATORS[f] for f in driver.FAMILIES}
        return dict(selection=summary["selection"], complete_frozen=complete,
                    planned=len(plan), passed=len(rows), families=dict(families),
                    automatic_clients=len(rows), automatic_bodies=len(rows),
                    callback_bodies=families["loop"], annotated_bodies=families["loop"],
                    controls=sum(len(r["controls"]) for r in rows),
                    audited=sum(r["audited"] for r in rows), native=4*len(rows),
                    complete_searches=len(rows), records=rows,
                    origins=dict(Counter(r["origin"] for r in rows)))
    except (OSError, TypeError, AttributeError, LookupError, ValueError, subprocess.SubprocessError) as error:
        raise ValueError(f"{where}: {error}") from error


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("directory", type=Path)
    cli.add_argument("--complete", action="store_true", help="require all 71 original rows")
    args = cli.parse_args()
    result = validate(args.directory)
    require(not args.complete or result["complete_frozen"], "missing original scalar rows")
    print(json.dumps(result, sort_keys=True, indent=2))
