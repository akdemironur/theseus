"""Isolated proof campaigns for the handoff after the serial stress measurements.

Every task uses a private copy of the same detached build and locked Cargo
inputs. The orchestrator never imports code from a generated proof archive.
"""
import ctypes
from pathlib import Path
import sys

HERE = Path(__file__).resolve()
sys.path.insert(0, str(HERE.parent))
import dispatch
import framework_extension_parts as private
import framework_groups as groups
import predecessor as p

# Conservative reservations. The largest prior child of a whole launch
# seed used 8.59 GiB, before the parent and system headroom. Never set --jobs.
SEED_MIB = 10240
HEAVY = {"fifo", "selected-mini", "selected-history", "scalar"}
MEDIUM = {"selected-list", "selected-ring", "selected-refarray", "reverse", "search"}
TRIAL = "20261218"


def base_pages(label):
    # The pilot's original reference commands, report jobs, original
    # timing measurements and fresh replay roots keep their normal policy.
    return label == "sample-seed" or label.startswith(("sample.", "frozen.", "fresh.", "proof-"))


def disable_huge_pages():
    """Linux process-local setting inherited by this worker's children only."""
    prctl = ctypes.CDLL(None).prctl
    p.require(prctl(41, 1, 0, 0, 0) == 0 and prctl(42, 0, 0, 0, 0) == 1,
              "cannot apply worker PR_SET_THP_DISABLE")


def allowance(group):
    return 9728 if group in HEAVY else 5120 if group in MEDIUM else 3584


def driver(A, label, leaves):
    """Choose work only by the detailed pinned plan. No command comes from a receipt."""
    P = A.plan
    if label.startswith("proof-") and label.removeprefix("proof-") in P.SEEDS:
        p.require(not leaves, "unexpected launch inputs")
        return lambda step: step.execute(label)
    if label in ("sample-launch", "sample-seed"):
        p.require(not leaves, "unexpected launch pilot inputs")

        def launch(step):
            step.call(*P.PY, "fuzz/proof_campaign.py", EPHYRA_SEED=TRIAL, EPHYRA_TESTS=1)
            root = P.legacy_run(step.out)
            results = p.read(root / "results.json")
            P.proof_origin(step.src, step.done["current-build"], root, legacy=results)
            expected = [r for r in P.manifest(step.src) if r["seed"] == TRIAL
                        and r["kind"] == "draw" and r["index"] == "0"]
            p.require(len(expected) == len(P.DENOMINATORS) == len(results), "pilot launch size")
            controls = P.validate_controls(expected, results)
            for result, row in zip(results, expected, strict=True):
                p.same([result["case"]["family"], result["point"], result["kind"], result["after"],
                        result["sha256"], len(result["native"])],
                       [row["family"], groups.PILOT, "draw", "pass", row["source_sha256"], 4],
                       "launch pilot")
            step.call(*P.PY, "fuzz/proof_report.py", root)
            return dict(cases=len(results), controls=controls)
        return launch
    if label == "sample-reference":
        p.require(not leaves, "unexpected reference inputs")

        def reference(step):
            root = step.out / "campaign"
            for mode in ("run", "check"):
                step.call(*P.PY, groups.CAMPAIGN, mode, root, *groups.settings(False, True))
            data = p.read(root/"report.json")
            for group in P.GROUPS:
                P.proof_origin(step.src, step.done["current-build"], P.one_dir(root/group))
            p.same(data["families"], dict.fromkeys(P.DENOMINATORS, 1), "pilot reference")
            return {k: v for k, v in data.items() if k != "parts"}
        return reference
    arm, _, key = label.partition(".")
    p.require(arm in ("frozen", "fresh", "sample"), "unknown campaign arm")
    fresh, pilot = arm == "fresh", arm == "sample"
    rows = groups.descriptors(fresh, pilot)
    if key:
        p.require(not leaves and key in rows, "unknown generated family")
        argv = rows[key]

        def generate(step):
            step.call(*argv, **groups.env(fresh))
            root, _, _ = groups.leaf(step.out, argv, fresh, step.done["current-build"]/"theseus")
            P.proof_origin(step.src, step.done["current-build"], root)
            return dict(key=key, root=str(root), log=p.digest(step.out/"000.log"),
                        commands=p.digest(step.out/"commands.json"))
        return generate
    p.require(label == arm and len(rows) == len(leaves), "incomplete generation")
    folders = {k: p.canonical(v) for k, v in zip(rows, leaves, strict=True)}
    return lambda step: groups.assemble(step, fresh, folders, pilot)


def run(A, original, work, label, leaves, *, replay=False, tree=None):
    action = driver(A, label, leaves)
    if not replay:
        work.mkdir()
    return private.perform(A, original, work, label, replay, action=action, tree=tree)


def task(A, j, original, prefix, label, mib, dependencies=None):
    previous = dependencies or {}
    args = [str(t.path/"result/job") for t, _ in previous.values()]
    history = {k: j.certificate(k) for k in previous}
    inputs = dict(context=prefix, label=label, dependencies=history)

    flags = ["--base-pages"] if base_pages(label) else []

    def command(out):
        return ["python3", "-I", "-B", str(HERE), str(A.HERE), str(original), str(out), label, *flags, *args]

    def verify(out):
        return run(A, original, out, label, args, replay=True, tree=j.tree)

    return dispatch.Task(label, inputs, A.HERE, command, verify, 14400, mib)


def leaves(A, j, original, prefix, arm):
    p.require(arm in ("sample", "frozen", "fresh"), "unknown plan")
    return {key: task(A, j, original, prefix, f"{arm}.{key}", allowance(key))
            for key in groups.descriptors(arm == "fresh", arm == "sample")}


def assemble(A, j, original, prefix, arm, results, lease):
    rows = leaves(A, j, original, prefix, arm)
    prior = {v.name: results[v.name] for v in rows.values()}
    merge = task(A, j, original, prefix, arm, 4096, prior)
    return dispatch.dispatch(j, "combine-" + arm, [merge], A.environment(), 1, lease)[arm]


def unpack(item):
    trial, result = item
    return trial.path / "result/job", result["coverage"]


def order(tasks):
    # Long tasks first. Admission skips a job while another job holds its
    # memory reservation. The order never changes classification or keys.
    costs = {"selected-mini": 1685, "selected-ring": 1048, "scalar": 986, "selected-history": 919,
             "selected-list": 695, "fifo": 642, "selected-refarray": 534, "guard": 528,
             "search": 487, "reverse": 444, "selected-dynamic": 371, "selected-unique": 332,
             "selected-queue": 252}
    def weight(t):
        if t.name.startswith("proof-"):
            return 1863 if t.name == "proof-20261219" else 1592
        return costs[t.name.split(".", 1)[1]]
    return sorted(tasks, key=weight, reverse=True)


def generate(A, j, original, prefix, workers, lease, register, serial):
    """The two frozen arms have no shared outputs or timing comparisons."""
    seeds = [task(A, j, original, prefix, "proof-"+seed, SEED_MIB) for seed in A.plan.SEEDS]
    fixed = leaves(A, j, original, prefix, "frozen")
    tasks = order([*seeds, *fixed.values()])
    print("Generating frozen arms", [t.name for t in tasks], flush=True)
    first = dispatch.dispatch(j, "generation-fixed", tasks, A.environment(), workers, lease)
    for t in seeds:
        register(t.name, *unpack(first[t.name]))
    serial("proof-report", [t.name for t in seeds])
    register("frozen", *unpack(assemble(A, j, original, prefix, "frozen", first, lease)))
    # Do not open the additional draw until the fixed denominator has passed.
    extra = order(leaves(A, j, original, prefix, "fresh").values())
    print("Generating additional seed", flush=True)
    second = dispatch.dispatch(j, "generation-fresh", extra, A.environment(), workers, lease)
    register("fresh", *unpack(assemble(A, j, original, prefix, "fresh", second, lease)))


if __name__ == "__main__":
    reader, source, result, name, *dependencies = sys.argv[1:]
    if base_pages(name):
        p.require(dependencies and dependencies.pop(0) == "--base-pages", "missing worker page policy")
        disable_huge_pages()
    A = p.load(reader)
    source, work = p.canonical(source), p.canonical(result)
    p.require(not work.is_relative_to(source) and not work.is_relative_to(A.HERE), "private output")
    run(A, source, work, name, dependencies)
