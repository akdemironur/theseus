"""Successor operations and their independent readers. Never execute recorded commands."""
from pathlib import Path
import resource
import sys
from time import monotonic

sys.path.insert(0, str(Path(__file__).resolve().parent))
import checkpoints
import dispatch
import framework_extension_parts as extensions
import framework_replay_parts as parts
import predecessor as p
import replay_jobs as jobs

HERE = Path(__file__).resolve()


def costs():
    me, children = (resource.getrusage(w) for w in (resource.RUSAGE_SELF, resource.RUSAGE_CHILDREN))
    return dict(elapsed_s=monotonic(), cpu_s=me.ru_utime+me.ru_stime+children.ru_utime+children.ru_stime,
                child_high_kib=children.ru_maxrss, self_high_kib=me.ru_maxrss)


def single(j, label, inputs, action):
    """Fresh work gets a readback before publication. A hit uses only the read path."""
    request = dict(name=label, inputs=inputs)
    trial, saved = j.lookup(label, request)
    path = trial.path
    if saved is not None:
        p.same(p.read(path / "request.json"), request, f"{label} request")
        p.same(action(path, False), saved["coverage"], label)
        measured = saved["usage"]
        p.require(all(type(measured[k]) in (int, float) and measured[k] >= 0 for k in costs())
                  and measured["elapsed_s"] > 0, f"{label} resource receipt")
        return path, saved["coverage"]
    before = costs()
    try:
        checkpoints.publish(path / "request.json", request)
        produced = action(path, True)
        p.same(produced, action(path, False), f"{label} independent readback")
    except BaseException as exc:
        j.finish(trial, "interrupted" if isinstance(exc, KeyboardInterrupt) else "failed",
                 dict(error=type(exc).__name__, detail=str(exc)))
        raise
    usage = costs()
    for k in ("elapsed_s", "cpu_s"):
        usage[k] -= before[k]
    j.finish(trial, "ok", dict(coverage=produced, usage=usage))
    return path, produced


def engine(A, j, original, context):
    state = context["compatibility"]["original"]["header"]

    def prepare(work, writing):
        return jobs.prepare(A, original, work, state, context["system"], writing)

    path, receipt = single(j, "resolver", dict(context=p.key(context)), prepare)
    return path / "current", receipt["lean_path"]


def cases(j, label, src, root, count, resolver, path, env, workers, lease):
    reader = parts.Reader(src, root, path)
    p.same(count, len(reader.names), "original plan size")
    tasks = [jobs.case_task(reader, label, name, resolver) for name in reader.names]
    pending = sorted(tasks, key=jobs.replay_order)
    results = dispatch.dispatch(j, label, pending, env, workers, lease)
    outputs = {n: results[f"{label}.{n}"][0].path / "result" for n in reader.names}
    stats = dispatch.summarize(results)

    def reconcile(attempt, writing):
        merge = parts.merge if writing else parts.validate
        report = merge(src, root, outputs, attempt / "checked", stats["busy_s"], path)
        p.require(report["planned"] == report["passed"] == len(report["rows"]) == count
                  and report["complete"] and not report["failures"], f"incomplete {label}")
        return dict(cases=count, modules=report["module_count"])

    return single(j, label, dict(count=count, root=str(root), stats=stats,
                                jobs={t.name: j.certificate(t.name) for t in tasks}), reconcile)


def serial(A, original, label, done, work, src, path, writing):
    """Run the original aggregate or tables stage with the same plan and readers."""
    p.require(label in ("aggregate", "fresh-aggregate", "tables", "proof-report"), "unexpected serial stage")
    folder = work / "stage"
    if label == "tables":
        src = work / "current"
        state = p.read(original / "ledger.json")
        jobs.copy_source(A, original, src, A.Tree(), state, writing)
    record = dict(stage=label, path=str(folder),
                  commands=[] if writing else p.read(folder / "commands.json"))
    step = A.Step(original, record, done, not writing)
    step.src = src
    result = step.execute(label)
    if label == "tables":
        p.require(not (folder / "000.log").read_bytes(), "diff check output")
        p.require(not any(line and not line.startswith("!! ") for line in
                          (folder / "001.log").read_text().splitlines()), "dirty copied checkout")
    elif label != "proof-report":
        jobs.aggregate_receipt(A, src, label, done, folder / "checked", path)
    return result


def extension_tasks(A, original, context):
    def task(group):
        label = "extension-" + group

        def command(path):
            return ["python3", "-I", "-B", str(HERE), str(A.HERE), str(original), str(path), group]

        def inspect(path):
            return extensions.execute(A, original, path, group, replay=True)

        return dispatch.Task(label, dict(context=context, group=group, plan=A.plan.EXTENSIONS[group]),
                             A.HERE, command, inspect, 7200, 5500)
    return [task(group) for group in A.plan.EXTENSIONS]


def worker(reader, original, result, group):
    A = p.load(reader)
    work = p.canonical(result)
    original = p.canonical(original)
    p.require(group in A.plan.EXTENSIONS and not work.is_relative_to(original)
              and not work.is_relative_to(A.HERE), "wrong extension target")
    work.mkdir()
    extensions.execute(A, original, work, group)


if __name__ == "__main__":
    worker(*sys.argv[1:])
