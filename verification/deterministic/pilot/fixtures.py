"""Public development fixtures. No acceptance ledger or prefix is an input."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path[:0] = [str(ROOT / p) for p in ("verification/continuation", "scripts", "fuzz")]
from checkpoints import Journal, publish
import framework_accept as A
import framework_campaign as campaign
import framework_replay_parts as parts
import generation
import panel_inputs
import predecessor as p

# Pins authenticate *only* which published development artifacts to read.
# A new generation uses the unmodified generator and independent report commands.
DEV_HEAD = "389eabbc073b62c3b24e1f50d10b8ab7688605eeb4f2b1c50b8021c2f1cfb81b"
SOURCE = "2ce955bdcc1ebaa1bc1e88cbedf12df816b0625c3b6a304da81abf7850e3a228"
POINT = panel_inputs.POINT


def generate(work, writing):
    """Reproduce the public inputs offline from Git and existing pinned packages."""
    src = work / "current"
    if writing:
        A.clone(work, ROOT, src, p.REVISION)
        A.packages(src, ROOT / ".lake/packages")
    p.same(A.Tree().snapshot(src, sources=True)["sha256"], SOURCE, "fixture sources")
    done = {}
    for label in ("current-build", "sample-launch", "sample-reference"):
        folder = work / label
        record = dict(path=label, commands=[] if writing else p.read(folder/"commands.json"))
        step = A.Step(work, record, done, not writing)
        if label == "current-build":
            A.plan.build(step, src)
        else:
            generation.driver(A, label, [])(step)
        p.same(step.index, len(record["commands"]), "fixture command count")
        done[label] = folder
    seal = A.Tree().snapshot(src)
    data = dict(build=seal, jobs={k:A.Tree().snapshot(v) for k,v in done.items()})
    if writing:
        publish(work / "generation.json", data)
    p.same(data, p.read(work / "generation.json"), "generation receipt")
    return work, done["sample-launch"], done["sample-reference"], p.key(data)


def published(folder):
    info = p.read(folder / "context.json")
    j = Journal(folder, info, A.Tree())
    p.same(j.head, DEV_HEAD, "development journal")
    results = []
    for name in ("sample-seed", "sample"):
        trial, rec = j.valid[name]
        p.same(j.snapshot(trial), rec["seal"], f"development job {name}")
        result = p.canonical(trial.path / "result")
        p.same([rec["result"]["metrics"]["status"], rec["result"]["metrics"]["returncode"]],
               ["ok",0], f"development worker {name}")
        verify = p.read(result / "job/commands.json")
        p.same([c["code"] for c in verify], [0,0], "development checks")
        results.append(result)
    seed, framework = results
    return framework, seed / "job", framework / "job", j.head


def inputs(folder, published_mode):
    work, seed, framework, receipt = published(folder) if published_mode else generate(folder, False)
    src, tree = work / "current", A.Tree()
    state = dict(sources=[tree.snapshot(src, sources=True)], builds=[tree.snapshot(src)])
    p.same(state["sources"][0]["sha256"], SOURCE, "development engine")
    p.same((src / ".git/HEAD").read_text().strip(), p.REVISION, "development revision")
    launcher = A.plan.legacy_run(seed)
    root = framework / "campaign"
    cli = src / ".lake/build/bin"
    digest = p.digest(cli / "theseus")
    spec = p.read(root / "inputs.json")
    p.same({k:v for k,v in spec.items() if k != "files"},
           dict(point=POINT, seed=None, tests=None, cli=digest), "development settings")
    for name, expected in spec["files"].items():
        file = p.canonical(src / name)
        p.require(file.is_relative_to(src), "foreign generator")
        p.same(p.digest(file), expected, "generator input")
    expected = [r for r in A.plan.manifest(src) if r["seed"] == "20261218"
                and r["index"] == "0" and r["kind"] == "draw"]
    manifest = {x["family"]:x for x in expected}
    results = p.read(launcher / "results.json")
    A.plan.proof_origin(src, cli, launcher, legacy=results)
    launch_controls = A.plan.validate_controls(expected, results)
    running = parts.frozen(src)
    groups = {name: A.plan.one_dir(root/name) for name in A.plan.GROUPS}
    reports = {name:p.read(root/name/"report.json") for name in groups}
    comparison = campaign.combine(reports, campaign.expected(None, None, POINT), False)
    p.same(comparison, p.read(root / "report.json"), "per-case reports")
    p.same(comparison["families"], dict.fromkeys(manifest, 1), "framework selection")
    for name, location in {"launch":launcher, **groups}.items():
        header, plan = running.case_plan(location)
        if name != "launch":
            A.plan.proof_origin(src, cli, location)
        records = results if name == "launch" else reports[name]["records"]
        for job, report in zip(plan, records, strict=True):
            family = job["family"]
            row = manifest[family]
            case = dict(family=family, **{k:int(row[k]) for k in ("shape","n","k")})
            checked = running.files(location, job, header["kind"])
            p.same([job["case"], job["point"], checked["source_sha256"]],
                   [case, POINT, row["source_sha256"]], "public draw")
            if name == "launch":
                p.same([report["case"], report["kind"], len(report["native"])],
                       [case, "draw", 4], "launch control")
            else:
                p.same(report["family"], family, "family report")
    done = {"proof-20261218":seed, "frozen":framework, "current-build":cli}
    binding = dict(receipt=receipt, state=state, cli=digest, manifest=p.key(expected), inputs=p.key(spec),
                   launch=dict(results=p.key(results), controls=launch_controls),
                   framework=dict(report=p.key(comparison), totals=comparison["totals"]))
    return work, done, groups, binding


def panel(out, done, groups, writing):
    # Recreate the six pairs, retaining the original ordinals in panel.json.
    # The framework jobs then use the full six groups to avoid repeating
    # the six cases when supplementing the ten missing families.
    with TemporaryDirectory() as tmp:
        folder = out if writing else Path(tmp).resolve()
        panel_inputs.prepare(A, done, folder / "panel")
        p.same(A.Tree().snapshot(folder / "panel"), A.Tree().snapshot(out / "panel"), "paired panel")
    return {"launch":out / "panel/launch", **groups}
