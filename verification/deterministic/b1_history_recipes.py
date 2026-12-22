"""Public recipe descriptions only. No imports of historical evaluators or transfer payloads."""

import b1_current_build as build
import b1_launch as launch
import b1_publicroots as public
from b1_coverage import key, need

ROOT = public.ROOT
SELF = "verification/deterministic/b1_history_recipes.py"
NAMES = (
    "v1-build", "evaluation-controls", "v1-transfer", "v1-controls",
    "v2-build", "v2-recheck", "v2-assisted", "v2-transfer", "v2-nested",
    "v3-snapshot", "v3-round1-recheck", "v3-round1-assisted", "v3-nested", "v3-fresh-paired",
    "v3-round2-recheck", "v3-round2-assisted", "v3-transfer", "v3-history-audit",
)
KEYS = ["legacy/" + n for n in NAMES]
BUILDS = ("v1-build", "v2-build")
V3 = "v3-snapshot"
SNAPSHOT = "scripts/framework_snapshot.py"
EVALUATE = "scripts/framework_evaluate.py"
R1, R2, R3 = (f"transfer/round{i}" for i in range(1, 4))
CHECKS = ("run", "check")
PIN = {
    "scripts/framework_accept_history.py": "1e991ee6bfd363664dc293c2196263572189b7cdd7d9253b49a85c20070175c8",
    "scripts/framework_accept_round1.py": "2a64436c7110fc09be9e052beff9153fa71ca0ddd2e844eabb1c87caffb70911",
    "scripts/framework_accept_round2.py": "76df3aa1fae86a25863bf344ba07c5b4ac0305d32ae79a9bcfafb5cd189289b6",
    "scripts/framework_accept_round3.py": "120ba068131edbe8f17450281a1466bde3e032ae4301128d8fa94b2d69638dde",
    SNAPSHOT: "ae512100ff0b56e38bd31d2930eec31b3c3b97ae29fdc183891b63d8a5915a11",
}
# Inputs copied before command 0. Copies must not share inodes with the originals.
INHERIT = {"v2-assisted": "v1-transfer", "v3-round2-recheck": "v2-transfer", "v3-round2-assisted": "v2-transfer"}
DIRECTORIES = ("first", "attempt", "frozen")


def location(root, name):
    need(name in NAMES, "historical recipe")
    if name == V3:
        return root / "legacy-inputs/v3"
    if name in NAMES[:9]:
        return root / "legacy-inputs" / ("v1" if name in NAMES[:4] else "v2")
    return ROOT


def out(root, name):
    return root / ("legacy-" + name)


def steps(root, name):
    """Exact public argv, working directory and environment. No process privileges."""
    src, work = location(root, name), out(root, name)
    template = launch.steps(root, "launch-build")
    if name in BUILDS:
        return [dict(s, cwd=str(src), env=dict(s["env"], TMPDIR=str(work / "tmp"),
                    EPHYRA_REGRESSIONS_DIR=str(work / f"regressions-{i}"))) for i, s in enumerate(template)]
    # Keep current B1 proofs and the frozen v3 snapshot check on distinct roots.
    if name == V3:
        exe = src / build.CLI
    elif src == ROOT:
        exe = root / build.OUTPUT / "theseus"
    else:
        exe = out(root, src.name + "-build") / "theseus"
    rows = []

    def call(*argv, project=False):
        i = len(rows)
        env = dict(template[0]["env"], TMPDIR=str(work / "tmp"),
                   EPHYRA_REGRESSIONS_DIR=str(work / f"regressions-{i}"), THESEUS=str(exe))
        if project:
            env.update(THESEUS_PROJECT=str(src))
        rows.append(dict(argv=[*public.PY, *map(str, argv)], cwd=str(src), log=f"{i:03}.log", env=env))

    def pair(script, *params, **kw):
        for op in CHECKS:
            call(script, op, *params, **kw)

    def combined(*args):
        for flags in ([], ["--check"]):
            call(*args, *flags)

    def snapshot(version):
        call(SNAPSHOT, "--check", src / "verification" / ("framework-" + version + ".json"))

    old, two, assisted = [out(root, n) for n in ("v1-transfer", "v2-transfer", "v2-assisted")]
    native = f"{R1}/observations.py"
    if name == "evaluation-controls":
        snapshot("v1")
        call("scripts/evaluation_smoke.py", work / "smoke", "--test")
        call("scripts/evaluation_interfaces.py", work / "interfaces", "--test")
        call("scripts/evaluation_classes.py", work / "classes")
    elif name in ("v1-transfer", "v2-transfer", "v3-transfer"):
        number = int(name[1])
        folder = (R1, R2, R3)[number - 1]
        if number != 1:
            call("tests/framework_transfer_report.py")
            call(f"{folder}/generators.py")
            call(f"{folder}/generators.py", "--replay", "paired", "5")
        call(f"{folder}/inputs.py", work)
        call(f"{folder}/attempt.py", work)
        pair(EVALUATE, work / "attempt", work / "first")
        pair(native, work / "frozen", work / "observations")
        if number == 1:
            combined(f"{R1}/evidence.py", work, work / "combined.json")
        else:
            version = ["--version", "3"] if number == 3 else []
            combined("scripts/framework_transfer_report.py", work, work / "combined.json", *version,
                     "--compare", src / folder / "initial-results.json")
    elif name == "v1-controls":
        call(f"{R1}/generators.py")
        call(f"{R1}/generators.py", "--replay", "paired", "1")
        pair(f"{R1}/regression.py", work / "minima")
        pair(f"{R1}/shrink.py", work / "synthetic")
    elif name == "v2-recheck":
        snapshot("v2")
        pair(EVALUATE, old / "attempt", work / "recheck", "--recheck", old / "first")
        pair(f"{R1}/regression.py", work / "minima", "--repaired")
    elif name == "v2-assisted":
        call(f"{R1}/test_assessed.py")
        call(f"{R1}/assist.py", work)
        pair(EVALUATE, work / "assisted-plan", work / "assisted", "--complete")
        combined(f"{R1}/assessed.py", work, work / "assessment.json")
    elif name in ("v2-nested", "v3-nested"):
        call(ROOT / R2 / "test_paired_regression.py")
        flags = ["--repaired"] if name == "v3-nested" else []
        pair(ROOT / R2 / "paired_regression.py", two / "attempt", work / "pairs", *flags, project=True)
        pair(ROOT / R2 / "prior.py", work / "prior", *flags, project=True)
    elif name == V3:
        snapshot("v3")
    elif name == "v3-round1-recheck":
        pair(EVALUATE, old / "attempt", work / "recheck", "--recheck", old / "first")
    elif name == "v3-round1-assisted":
        pair(EVALUATE, assisted / "assisted-plan", work / "recheck", "--recheck", assisted / "assisted", "--complete")
    elif name == "v3-fresh-paired":
        pair("scripts/framework_paired_clients.py", work / "fresh")
        call("tests/framework_paired_clients.py", work / "fresh")
    elif name in ("v3-round2-recheck", "v3-round2-assisted"):
        mode = name.rsplit("-", 1)[1]
        seen = work / "observed"
        call("tests/framework_transfer_repair.py")
        call(EVALUATE, "freeze", work / "frozen/sources", seen / "frozen")
        plan, flags = work / "attempt", ["--recheck", work / "first"]
        if mode == "assisted":
            call(f"{R2}/assist.py", work)
            plan, flags = work / "assisted-attempt", ["--complete"]
        pair(EVALUATE, plan, work / mode, *flags)
        pair(native, seen / "frozen", seen / "observations")
        combined("scripts/framework_transfer_repair.py", mode, work, work / "result.json",
                 "--compare", src / R2 / (mode + "-results.json"))
    else:
        need(name == "v3-history-audit", "unimplemented historical stage")
        args = [out(root, "v3-round1-assisted") / "recheck", out(root, "v3-round2-assisted") / "assisted",
                out(root, "v3-transfer") / "first", work / "post"]
        pair("scripts/framework_history_audit.py", *args)
        call("tests/framework_history_audit.py", *args)
    return rows


def inheritance(root, name):
    return [(out(root, INHERIT[name]) / d, out(root, name) / d) for d in DIRECTORIES] if name in INHERIT else []


def bind(root, src, name):
    first = steps(root, name)[0]
    spec = dict(policy=key([public.c.policies()[0]["plan_sha256"], name]), lane="serial", revision=src["commit"])
    return dict(keys=["legacy/" + name], lane="serial", revision=src["commit"], condition=None,
                policy=key([spec]), output=out(root, name).name, argv=first["argv"], env=first["env"])
