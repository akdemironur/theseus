"""Linux job accounting for the two public edits. One process group per command."""
import os
import select
import signal
import subprocess
import time

VERSION = "theseus.warm.process/1"
LIMIT = 240
NS = 10**9


def kill_group(child):
    try:
        os.killpg(child.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass


def run(command, stdout, stderr, *, stdin=None, observe=None):
    """Retain both streams on disk even when a Lake process must be stopped."""
    load = [round(n * 1000) for n in os.getloadavg()]
    utc = time.time_ns()
    start = time.monotonic_ns()
    deadline = start + command["timeout"] * NS
    try:
        child = subprocess.Popen(command["args"], cwd=command["cwd"], env=command["env"],
                                 stdin=stdin, stdout=stdout, stderr=stderr, start_new_session=True)
    except OSError as error:
        stderr.write((str(error) + "\n").encode())
        end = time.monotonic_ns()
        return dict(code=None, elapsedNs=end-start, usage=dict(
            outcome="launch-error", errno=error.errno, startNs=start, endNs=end,
            utcNs=utc, loadMilli=load))
    killed = False
    try:
        if observe is not None:
            observe(child.pid)
        # poll the child itself. A closed output stream is not an exit.
        fd = os.pidfd_open(child.pid)
        try:
            poller = select.poll()
            poller.register(fd, select.POLLIN)
            left = deadline - time.monotonic_ns()
            if left <= 0 or not poller.poll((left + 999999) // 1000000):
                kill_group(child)
                killed = True
        finally:
            os.close(fd)
        _, status, stats = os.wait4(child.pid, 0)
        child.returncode = os.waitstatus_to_exitcode(status)
        end = time.monotonic_ns()
    except BaseException:
        if child.returncode is None:
            kill_group(child)
            child.wait()
        raise
    reason = "timeout" if killed or end > deadline else "failed" if child.returncode else "passed"
    return dict(code=child.returncode, elapsedNs=end-start, usage=dict(
        outcome=reason, startNs=start, endNs=end, utcNs=utc, loadMilli=load,
        pid=child.pid, killed=killed, userUs=round(stats.ru_utime * 10**6),
        systemUs=round(stats.ru_stime * 10**6), peakKiB=stats.ru_maxrss))


def successful(command, record, *, measured=False):
    """Return the command and completion fields used by the source-specific checks.

    Older elapsed-only receipts remain readable for development comparisons.
    A caller requiring process counters must explicitly request measured=True.
    """
    command, record = command.copy(), record.copy()
    elapsed = record["elapsedNs"]
    if (type(elapsed) is not int or not 0 < elapsed <= LIMIT * NS
            or type(command["timeout"]) is not int or command["timeout"] != LIMIT):
        raise ValueError("job elapsed or deadline")
    if "watch" not in command and not measured:
        if any(k in record for k in ("usage", "watch")):
            raise ValueError("unmatched process status")
        return command, record
    if command.pop("watch", None) != VERSION or record.pop("watch", None) != VERSION:
        raise ValueError("missing process status")
    usage = record.pop("usage", None)
    if not isinstance(usage, dict) or set(usage) != {
        "startNs", "endNs", "utcNs", "loadMilli", "pid", "killed", "outcome", "userUs", "systemUs", "peakKiB"
    }:
        raise ValueError("incomplete process status")
    load = usage["loadMilli"]
    if (not isinstance(load, list) or len(load) != 3 or
            any(type(v) is not int or v < 0 for v in [*load, usage["userUs"], usage["systemUs"]]) or
            any(type(usage[k]) is not int or usage[k] <= 0
                for k in ("startNs", "endNs", "utcNs", "pid", "peakKiB")) or
            usage["endNs"] - usage["startNs"] != elapsed or usage["killed"] is not False or
            usage["outcome"] != "passed" or type(record["code"]) is not int or record["code"] != 0):
        raise ValueError("invalid process status")
    return command, record


def serial(records):
    """Check completed jobs in producer order after individual validation."""
    last = 0
    legacy = None
    for record in records:
        if legacy is None:
            legacy = "watch" not in record
        if legacy != ("watch" not in record):
            raise ValueError("mixed process coverage")
        if not legacy:
            usage = record["usage"]
            if usage["startNs"] < last:
                raise ValueError("nonserial process order")
            last = usage["endNs"]
