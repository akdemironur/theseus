"""Regenerate the Guard comparison and validate the retained evidence."""
from argparse import ArgumentParser
from collections import Counter
from dataclasses import asdict
from hashlib import sha256
import json
import math
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import guard_comparison as driver
from comparison_cases import DENOMINATORS, frozen
from comparison_validation import (observations, read, regenerate, require, same,
                                   successful_lean, versions)
from proof_campaign import ROOT, check_axioms, checked, draws, screen, translate
from source_views import digest


CONTROLS = ["omitted_outcome", "stale_source", "edited_id"]


def selection(summary):
    mode = summary["selection"]
    direct, fixed, point = mode["direct"], mode["frozen"], mode["point"]
    require(type(direct) is bool and type(fixed) is bool and direct != fixed, "invalid sample mode")
    require(point is None or (fixed and isinstance(point, str) and point), "invalid replay point")
    same(sorted(mode), ["direct", "frozen", "point"], "selection fields")
    if fixed:
        plan = frozen("guard", point)
        same(len(plan), 1 if point else DENOMINATORS["guard"], "frozen denominator")
    else:
        plan = [(c, key) for _, key, c in draws("guard")]
    require(plan, "empty plan")
    same(summary["planned"], [(asdict(c), key) for c, key in plan], "draw selection or order")
    same(summary["passed"], len(plan), "passed count")
    same(summary["failures"], [], "incomplete campaign")
    require("error" not in summary, "failed provider")
    return plan


def command(record, key, args, status=0):
    item = record["commands"][key]
    same(item["cmd"], list(map(str, args)), key + " invocation")
    same(item["status"], status, key + " status")
    elapsed = item["wall_s"]
    require(type(elapsed) in (int, float) and math.isfinite(elapsed) and 0 < elapsed <= 240,
            key + " stage timing")
    return item


def report(command_data, out="", err=""):
    same(command_data["stdout"], out, "command output")
    same(command_data["stderr"], err, "command diagnostics")


def artifacts(folder, original, record, texts, extra):
    same(sorted(record["commands"]), sorted([*texts, "kernel", *extra]), "stage set")
    for suffix in (".lean", ".olean"):
        same(sorted(p.stem for p in folder.glob("*" + suffix)), sorted(texts), suffix + " file set")
    audited = 0
    for name, text in texts.items():
        src = original / (name + ".lean")
        args = ["lake", "env", "lean", "-j1", "-M2200", "-R", original,
                "-o", src.with_suffix(".olean"), src]
        item = command(record, name, args)
        output = successful_lean(folder, name, text, item)
        same(item["source_sha256"], digest(text), name + " source hash")
        obj = (folder / (name + ".olean")).read_bytes()
        same(item["olean_bytes"], len(obj), name + " object size")
        same(item["olean_sha256"], sha256(obj).hexdigest(), name + " object hash")
        if name == "Audit":
            same(item["stderr"], "", "audit stderr")
            printed = re.findall(r"^'Campaign\.(\w+)' ", output, re.M)
            same(printed, re.findall(r"^#print axioms (\S+)", text, re.M), "audit roots")
            audited = check_axioms(text, output, "Campaign")
            same(audited, 15, "audit size")
        else:
            report(item)
    report(command(record, "kernel", ["lake", "env", "leanchecker", *texts]))
    return audited


def cpp_file(folder, cpp):
    source = folder / "case.cpp"
    require(not source.is_symlink() and source.read_bytes() == cpp.encode(), "changed C++ bytes")


def provider(root, tmp, summary, plan):
    prefixes = {c.render("source").split("int main()")[0] for c, _ in plan}
    same(len(prefixes), 1, "implementation count")
    prefix, = prefixes
    same(summary["common_sha256"], digest(prefix), "implementation digest")
    folder = root / "provider"
    cpp_file(folder, prefix)
    record = summary["provider"]
    same(record["stage"], "pass", "provider result")
    require("error" not in record, "provider failure")
    original = Path(record["commands"]["ImplementationInput"]["cmd"][-1]).parent
    require(original.is_absolute() and original.name == folder.name, "provider directory")
    args = ["import", "case.cpp", "ImplementationInput.lean", "--name", "Campaign.library", "--library"]
    expected = "Checked case.cpp as Campaign.library in ImplementationInput.lean\n"
    for key, flags in (("write", ["--write"]), ("read", [])):
        report(command(record, key, [original.parent / "theseus", *args, *flags]), expected)
    # Independently regenerate the native model from the checkout CLI.
    for link in (".lake", "lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        (tmp / link).symlink_to(ROOT / link)
    (tmp / "case.cpp").write_text(prefix)
    checked(os.environ["THESEUS"], *args, "--write", cwd=tmp)
    checked(os.environ["THESEUS"], *args, cwd=tmp)
    data = (tmp / "ImplementationInput.lean").read_text()
    screen(data)
    require(digest(prefix) in data, "common native import digest")
    artifacts(folder, original, record, {"ImplementationInput": data, **dict(driver.shared())}, ["write", "read"])
    return original.parent


def row(folder, original, c, key, program):
    cpp_file(folder, c.render("source"))
    prediction = driver.input_record(c, key)
    same(read(folder / "input.json"), prediction, "case predictions")
    result = read(folder / "result.json")
    for name, value in dict(prediction, stage="pass", controls=CONTROLS,
                            assisted_body=True, assisted_cut=True, automatic_client=True).items():
        same(result[name], value, name)
    require("error" not in result, "failure in retained case")
    observations(result, c.spec()["allowed"], nodes=500000)
    args = [original.parent / "theseus", "import", "case.cpp", "Program.lean", "--name", "Campaign.program"]
    for stage in ("stale", "edited"):
        report(command(result, stage, args, 1), err="Missing or stale translation Program.lean. "
               "Review and refresh with --write\n")
    report(command(result, "fresh", args), "Checked case.cpp as Campaign.program in Program.lean\n")
    proofs = driver.modules(c, program)
    count = artifacts(folder, original, result, proofs, ["stale", "edited", "fresh"])
    elapsed = result["elapsed"]
    require(type(elapsed) in (int, float) and math.isfinite(elapsed) and
            elapsed >= sum(data["wall_s"] for data in result["commands"].values()), "invalid total time")
    return dict(family="guard", point=key, source_sha256=prediction["source_sha256"],
                spec_sha256=prediction["spec_sha256"], structure_sha256=prediction["structure_sha256"],
                first=dict(caller=True, client=True), body_class="assisted", cut_class="assisted",
                controls=CONTROLS, audited=count, elapsed=elapsed)


def validate(directory):
    """Validate proofs, observations and controls against regenerated inputs. Never run stored commands."""
    root = Path(directory).resolve()
    where = root
    try:
        summary = read(root / "summary.json")
        same(summary["driver_sha256"], digest(Path(driver.__file__).read_text()), "driver revision")
        same(summary["code"], driver.source_versions(), "source versions")
        versions(root)
        direct = summary["selection"]["direct"]
        with TemporaryDirectory() as tmp:
            work = Path(tmp)
            with regenerate(work, summary["settings"], direct):
                plan = selection(summary)
                folders = [f"{i:03d}-guard" for i in range(len(plan))]
                dirs = [p for p in root.iterdir() if p.is_dir()]
                same(sorted(d.name for d in dirs), sorted([*folders, "regressions", "provider"]), "case folders")
                require(not any(d.is_symlink() for d in dirs), "linked campaign directory")
                where = root / "provider"
                original = provider(root, work, summary, plan)
                rows = []
                for name, (case, point) in zip(folders, plan, strict=True):
                    where = root / name
                    scratch = work / name
                    scratch.mkdir()
                    (scratch / "case.cpp").write_text(case.render("source"))
                    program = translate(scratch, True)
                    entry = row(where, original / name, case, point, program)
                    replay = direct and "EPHYRA_REPLAY" in summary["settings"] and not rows
                    entry["origin"] = "replay" if replay else "edge" if point.startswith("edge-") else "draw"
                    rows.append(entry)
        same(summary["shapes"], len({r["structure_sha256"] for r in rows}), "shape count")
        same(summary["sources"], len({r["source_sha256"] for r in rows}), "source count")
        n = len(rows)
        return dict(selection=summary["selection"], planned=len(plan), passed=n,
                    complete_frozen=not direct and n == DENOMINATORS["guard"],
                    automatic_clients=n, automatic_bodies=0, assisted_bodies=n,
                    automatic_cuts=0, assisted_cuts=n, native=4*n, complete_searches=n,
                    controls=sum(len(r["controls"]) for r in rows),
                    audited=sum(r["audited"] for r in rows), records=rows,
                    origins=dict(Counter(r["origin"] for r in rows)))
    except (OSError, TypeError, AttributeError, LookupError, ValueError, subprocess.SubprocessError) as error:
        raise ValueError(f"{where}: {error}") from error


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("directory")
    parser.add_argument("--complete", action="store_true", help="require all 17 comparison rows")
    args = parser.parse_args()
    result = validate(args.directory)
    require(not args.complete or result["complete_frozen"], "missing original Guard rows")
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
