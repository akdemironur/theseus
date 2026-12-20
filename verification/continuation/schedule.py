"""Check worker telemetry independently of successful evidence validation.

A killed writer can leave complete job receipts without a final pool event.
Keep those command costs visible. Never invent a batch duration, memory
sample or performance comparison for an interrupted publication.
"""
from collections import Counter, defaultdict
import json
import math
import os
import re
import signal


def check(condition, label):
    if not condition:
        raise ValueError(f"invalid scheduler {label}")


def same(left, right, label):
    def encode(data):
        return json.dumps(data, sort_keys=True, allow_nan=False)
    check(encode(left) == encode(right), label)


def fields(d, names, label):
    check(isinstance(d, dict) and set(d) == set(names.split()), label)


def nat(x):
    return type(x) is int and x >= 0


def number(x):
    return type(x) in (int, float) and math.isfinite(x) and x >= 0


def close(x, y, label):
    check(number(x) and math.isclose(x, y, rel_tol=1e-12, abs_tol=1e-12), label)


def sample(s):
    fields(s, "available_kib mem_available_kib cpu_slots swap_total_kib swap_free_kib "
           "swap_in swap_out oom psi_some psi_full cgroups", "sample")
    for key, v in s.items():
        if key.startswith("psi_"):
            check(number(v) and v <= 100, "pressure")
        elif key != "cgroups":
            check(nat(v), "memory counters")
    check(s["cpu_slots"] and s["swap_free_kib"] <= s["swap_total_kib"]
          and type(s["cgroups"]) is dict, "host capacity")
    available = s["mem_available_kib"]
    for path, c in s["cgroups"].items():
        check(path == "/sys/fs/cgroup" or path.startswith("/sys/fs/cgroup/"), "cgroup path")
        fields(c, "current high maximum swap swap_max events", "cgroup sample")
        fields(c["events"], "high max oom oom_kill", "cgroup events")
        check(nat(c["current"]) and nat(c["swap"]) and all(map(nat, c["events"].values()))
              and (c["swap_max"] is None or nat(c["swap_max"])), "cgroup counters")
        for cap in (c["high"], c["maximum"]):
            if cap is not None:
                check(nat(cap), "memory limit")
                available = min(available, max(0, cap-c["current"]) // 1024)
    check(available == s["available_kib"], "memory headroom")
    return available


def pressure(first, observed, reserve):
    check(first["cgroups"].keys() == observed["cgroups"].keys(), "pressure domains")
    if observed["available_kib"] < reserve:
        return "reserve"
    for path, row in observed["cgroups"].items():
        prior = first["cgroups"][path]["events"]
        if any(row["events"][e] > prior[e] for e in ("max", "high")):
            return "cgroup"
    if observed["psi_some"] >= 1 or observed["psi_full"] >= .1:
        return "pressure"
    delta = sum(observed[k] - first[k] for k in ("swap_in", "swap_out"))
    if delta > 0 and (delta * os.sysconf("SC_PAGE_SIZE") >= 2**20 or
                      observed["swap_free_kib"] * 10 < observed["swap_total_kib"]):
        return "swap"


def sampling(s, changes=()):
    n, minimum = s["samples"], s["min_available_kib"]
    check(nat(n), "sample count")
    first, last, throttle = s["first"], s["last"], s["throttle"]
    if n == 0:
        check(first is last is throttle is minimum is None and not s["results"], "absent sample")
        return
    observed = {1: first}
    if n == 1:
        same(first, last, "single sample")
    observed[n] = last
    blocked = []
    if throttle is not None:
        check(type(throttle) is dict, "throttle type")
        # Check each backoff against its own baseline and each return to
        # normal admission against two low-pressure samples five seconds apart.
        transitions = throttle.get("transitions", [])
        check(type(transitions) is list, "transition list")
        if "transitions" in throttle:
            check(bool(transitions), "empty transition list")
        previous, offset, baseline = 0, 0, first

        def observe(mark):
            nonlocal previous, offset
            at = mark["at_ns"]
            check(nat(at) and at > offset, "transition time")
            offset = at
            i = mark["sample"]
            check(nat(i) and previous < i <= n, "throttle index")
            if i in observed:
                same(observed[i], mark["observed"], "throttle sample")
            observed[i] = mark["observed"]
            previous = i
            sample(observed[i])
            return observed[i]

        initial = {k: v for k, v in throttle.items() if k != "transitions"}
        for index, event in enumerate([initial, *transitions]):
            if index % 2 == 0:
                fields(event, "reason sample observed at_ns", "throttle")
                reason = pressure(baseline, observe(event), 1024*s["reserve_mib"])
                check(reason and reason == event["reason"], "throttle reason")
                blocked.append([offset, math.inf])
            else:
                fields(event, "quiet resumed", "recovery")
                for key in ("quiet", "resumed"):
                    mark = event[key]
                    fields(mark, "sample observed at_ns", "recovery sample")
                    now = observe(mark)
                    if key == "quiet":
                        baseline = now
                    else:
                        check(offset-event["quiet"]["at_ns"] >= 5*10**9, "short recovery")
                        blocked[-1][1] = offset
                    check(not pressure(baseline, now, 1024*s["reserve_mib"]), "pressure during recovery")
                    baseline = now
        check(offset-blocked[0][0] <= s["elapsed_s"]*10**9 + 2, "transition span")
        active = 0
        for moment, delta in sorted(changes):
            check(initial["sample"] != 1 or moment >= blocked[0][0], "initial throttle")
            if delta == 1 and active:
                check(all(not left <= moment < right for left, right in blocked), "throttled start")
            active += delta
    # A failed batch may end on a critical sample. A successful batch
    # would have aborted on any OOM or dangerously low capacity.
    if not s["pending"] and s["signum"] is None and all(
            r["status"] == "ok" for r in s["results"].values()):
        check(nat(minimum) and minimum >= s["reserve_mib"]*256, "critical capacity")
        for mark in observed.values():
            check(first["oom"] == mark["oom"] and first["cgroups"].keys() == mark["cgroups"].keys(),
                  "host OOM or changed cgroups")
            for path, group in mark["cgroups"].items():
                check(all(first["cgroups"][path]["events"][k] == group["events"][k]
                          for k in ("oom", "oom_kill")), "cgroup OOM")
    lowest = min(sample(t) for t in observed.values())
    check(nat(minimum) and minimum <= lowest and (len(observed) < n or minimum == lowest),
          "minimum available memory")


def attempt(name, kind, r):
    check(type(r["label"]) is str and r["label"] and re.fullmatch("[0-9a-f]{32}", r["batch"])
          and nat(r["workers"]) and 1 <= r["workers"] <= 6 and nat(r["reserve_mib"])
          and r["reserve_mib"] > 0, "batch metadata")
    common = "label batch workers reserve_mib"
    if "metrics" not in r:
        fields(r, common + " launched reason", "pending fields")
        check(kind == "interrupted" and type(r["launched"]) is bool
              and r["reason"] == "no terminal worker receipt", "pending disposition")
        return
    check(nat(r["started_ns"]) and r["started_ns"] > 0, "worker start")
    m = r["metrics"]
    fields(m, "key pid status returncode wall_s cpu_s peak_kib samples stray", "worker metrics")
    check(m["key"] == name and nat(m["pid"]) and m["pid"] > 0
          and type(m["returncode"]) is int and type(m["stray"]) is bool
          and number(m["wall_s"]) and m["wall_s"] > 0 and number(m["cpu_s"])
          and nat(m["peak_kib"]) and nat(m["samples"]), "worker result")
    status = m["status"]
    check(status in ("ok", "failed", "timeout", "rss", "interrupted"), "worker status")
    extra = ""
    if status == "ok":
        check(not m["stray"] and m["returncode"] == 0 and m["peak_kib"] > 0, "worker success")
        if kind == "failed":
            # A zero exit is still a failure when the writer rejects the evidence.
            check(type(r.get("error")) is str, "inspection failure")
            extra = " error"
        else:
            check(kind == "ok", "successful job")
            extra = " coverage"
    else:
        check(kind == ("interrupted" if status == "interrupted" else "failed"), "job failure")
        check(status != "failed" or m["returncode"] or m["stray"], "failure reason")
    fields(r, common + " started_ns metrics" + extra, "worker fields")


def pool_event(event, rows):
    fields(event, "label batch jobs stats", "batch fields")
    s = event["stats"]
    fields(s, "workers max_running reserve_mib poll_s samples elapsed_s cpu_s sum_wall_s peak_kib "
           "worker_utilization avg_cpus min_available_kib first last throttle signum pending running results",
           "pool fields")
    same(event["jobs"], {name: i for name, (i, _) in rows.items()}, "attempt mapping")
    settings = [event["label"], s["workers"], s["reserve_mib"]]
    for _, r in rows.values():
        same(settings, [r["label"], r["workers"], r["reserve_mib"]], "settings")
    metrics = {k: r["metrics"] for k, (_, r) in rows.items() if "metrics" in r}
    same(s["results"], metrics, "worker receipts")
    check(type(s["pending"]) is list and s["running"] == []
          and sorted(s["pending"]) == sorted(rows.keys() - metrics.keys()), "unfinished jobs")
    check(s["poll_s"] == .08 and (s["signum"] is None or type(s["signum"]) is int and
          s["signum"] in (signal.SIGHUP, signal.SIGINT, signal.SIGTERM)), "poll or signal")
    elapsed = s["elapsed_s"]
    check(number(elapsed) and elapsed > 0, "elapsed")
    cpu = math.fsum(m["cpu_s"] for m in metrics.values())
    busy = math.fsum(m["wall_s"] for m in metrics.values())
    close(s["cpu_s"], cpu, "CPU sum")
    close(s["sum_wall_s"], busy, "wall sum")
    close(s["worker_utilization"], busy / (elapsed*s["workers"]), "utilization")
    close(s["avg_cpus"], cpu / elapsed, "mean CPUs")
    changes = []
    for name, m in metrics.items():
        start = rows[name][1]["started_ns"]
        stop = start + round(m["wall_s"] * 1e9)
        check(stop > start and m["samples"] <= s["samples"] + 1, "worker window")
        changes.extend([(start, 1), (stop, -1)])
    active = peak = 0
    for _, delta in sorted(changes):
        active += delta
        peak = max(active, peak)
    check(nat(s["max_running"]) and s["max_running"] == peak <= s["workers"], "peak concurrency")
    check(not changes or max(changes)[0] - min(changes)[0] <= elapsed * 1e9 + 2, "batch duration")
    rss = sorted((m["peak_kib"] for m in metrics.values()), reverse=True)
    check(nat(s["peak_kib"]) and max(rss, default=0) <= s["peak_kib"] <= sum(rss[:peak]), "peak RSS")
    sampling(s, changes)


def _validate(j):
    """Validate every recorded batch, including superseded work and negative exits."""
    by_batch = defaultdict(dict)
    history, dispositions = Counter(), Counter()
    for (name, i), terminal in j.finished.items():
        kind, r = terminal["kind"], terminal["result"]
        history[kind] += 1
        if "batch" not in r:
            continue  # serial coordinator actions and crash recovery
        attempt(name, kind, r)
        dispositions[kind] += 1
        rows = by_batch[r["batch"]]
        check(name not in rows, "duplicate job within batch")
        rows[name] = i, r
    for kind in ("ok", "failed", "interrupted"):
        check(j.history[kind] == history[kind], "terminal count")
    check(j.history["pool"] == len(j.scheduling), "pool count")
    seen, reported = set(), []
    for event in j.scheduling:
        batch = event["batch"]
        check(batch in by_batch and batch not in seen, "unbound or duplicate pool")
        seen.add(batch)
        pool_event(event, by_batch[batch])
        reported.append(event["stats"])
    metrics = [r["metrics"] for group in by_batch.values() for _, r in group.values() if "metrics" in r]
    return dict(batches=len(by_batch), reports=len(reported), missing_reports=sorted(by_batch.keys()-seen),
                measured_workers=len(metrics), worker_status=dict(Counter(m["status"] for m in metrics)),
                attempts=dict(dispositions), without_metrics=dispositions.total()-len(metrics),
                cpu_s=math.fsum(m["cpu_s"] for m in metrics),
                sum_wall_s=math.fsum(m["wall_s"] for m in metrics),
                reported_elapsed_s=math.fsum(s["elapsed_s"] for s in reported),
                max_running=max((s["max_running"] for s in reported), default=0),
                reported_peak_kib=max((s["peak_kib"] for s in reported), default=0),
                throttled=sum(s["throttle"] is not None for s in reported))


def validate(j):
    """Cross-check journal telemetry on both publication and read-only verification."""
    try:
        return _validate(j)
    except (KeyError, TypeError, AttributeError, OverflowError) as exc:
        raise ValueError(f"malformed schedule record: {exc}") from exc
