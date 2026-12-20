"""Isolated development inputs for replay equivalence, never a campaign denominator."""
import json
from pathlib import Path
import shutil


POINT = "20261218:0"
FAMILIES = ("guard", "queue", "dynamic", "list", "ring", "mini")
BUILD_LINKS = {".lake", "lean-toolchain", "lakefile.toml", "lake-manifest.json"}


def prepare(A, done, work):
    """Copy six matched pairs from an already validated original prefix.

    Return launch and framework roots for framework_replay.case_plan/files.
    Their ordinals are local. The unchanged generation records and original
    indices are bound in panel.json. No shell, Lean or generator is run.
    """
    old = Path(done["proof-20261218"])
    frozen = Path(done["frozen"])
    work = Path(work).absolute()
    A.check(work.resolve() == work and
            all(p.resolve() == p and not work.is_relative_to(p.parent) and not p.is_relative_to(work)
                for p in (old, frozen)), "private replay workspace required")
    work.mkdir(parents=True, exist_ok=True)
    A.check(not any(work.iterdir()), "occupied replay workspace")
    src = {"launch": A.plan.legacy_run(old),
           **{g: A.plan.one_dir(frozen / "campaign" / g) for g in ("guard", "selected")}}
    indices = {}
    for g, path in src.items():
        A.check(path.resolve() == path, "indirect input root")
        indices[g] = A.digest(path / ("inputs.json" if g == "launch" else "summary.json"))
    indices["results"] = A.digest(src["launch"] / "results.json")
    inputs = A.read(src["launch"] / "inputs.json")
    results = A.read(src["launch"] / "results.json")
    summaries = {g: A.read(src[g] / "summary.json") for g in ("guard", "selected")}
    first, second = work / "launch", work / "framework"
    first.mkdir()
    second.mkdir()
    copies = []

    def copy(group, name, dst):
        source = src[group] / name
        A.check(source.resolve() == source and source.is_dir(), f"missing or indirect {source}")
        dst.mkdir()
        skipped = []
        for path in sorted(source.rglob("*")):
            rel = path.relative_to(source)
            target = dst / rel
            if path.is_symlink():
                A.check(str(rel) in BUILD_LINKS, f"unexpected symbolic link {rel}")
                skipped.append(str(rel))
            elif path.is_dir():
                target.mkdir()
            else:
                A.check(path.is_file(), f"special file {path}")
                before = A.digest(path)
                shutil.copyfile(path, target)
                A.check(A.digest(target) == before == A.digest(path), f"changed replay file {path}")
        copies.append(dict(group=group, source=name, target=str(dst.relative_to(work)),
                           omitted_links=skipped, seal=A.Tree().snapshot(dst)))

    copy("launch", "new", first / "new")
    copy("guard", "provider", second / "provider")
    launch, manifests, planned = [], [], []
    for i, family in enumerate(FAMILIES):
        group = "guard" if family == "guard" else "selected"
        kind = "result.json" if group == "guard" else "selection.json"
        j, = (j for j, (tag, point, case) in enumerate(inputs)
              if tag == "draw" and point == POINT and case["family"] == family)
        case = inputs[j][2]
        choices = summaries[group]["planned"]
        k, = (k for k, row in enumerate(choices)
              if (row[:2] if group == "guard" else [row["case"], row["point"]]) == [case, POINT])
        name = f"{i:03d}-{family}"
        copy("launch", f"{j:03d}-{family}", first / name)
        copy(group, f"{k:03d}-{family}", second / name)
        m = A.read(first / name / "manifest.json")
        r = A.read(second / name / kind)
        A.history.same(m, results[j], "legacy result")
        A.history.same([m["kind"], m["point"], m["case"], m["stage"], m["after"], r["case"],
                        r["point"], r["stage"]], ["draw", POINT, case, "complete", "pass", case, POINT, "pass"],
                       "development pair")
        expected = [m["sha256"], A.plan.hash_text(json.dumps(m["spec"], sort_keys=True, separators=(",", ":"))),
                    A.plan.hash_text(m["structure"])]
        keys = ("source", "spec", "structure")
        A.history.same([r[key + ("_sha256" if group == "guard" else "")] for key in keys],
                       expected, "paired source, specification and structure")
        A.history.same([A.digest(root / name / "case.cpp") for root in (first, second)],
                       [expected[0]] * 2, "copied C++ input")
        launch.append(inputs[j])
        manifests.append(m)
        planned.append(choices[k])
    A.write(first / "inputs.json", launch)
    A.write(first / "results.json", manifests)
    A.write(second / "summary.json", dict(planned=planned, provider=summaries["guard"]["provider"],
                                         development_subset=True))
    A.write(work / "panel.json", dict(point=POINT, families=list(FAMILIES), purpose="development replay only",
                                     origins={k: str(p) for k, p in src.items()}, indices=indices, copies=copies))
    return [first, second]
