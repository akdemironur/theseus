"""Single-writer, append-only receipts for exact jobs within a continuation.

The lock owner is responsible for checking the frozen context first. A
receipt is a checkpoint for this run only. A new run never consults it.
"""
from collections import Counter
from dataclasses import dataclass
import os
from pathlib import Path
import re
import time
from uuid import uuid4

from predecessor import canonical, encode, key, read, require, same


def publish(path, data):
    """Atomic no-clobber publication. Incomplete writes have no receipt name."""
    tmp = path.parent / (".writing-" + uuid4().hex)
    with tmp.open("xb") as stream:
        stream.write(encode(data) + b"\n")
        stream.flush()
        os.fsync(stream.fileno())
    os.link(tmp, path, follow_symlinks=False)
    tmp.unlink()
    fd = os.open(path.parent, os.O_DIRECTORY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


@dataclass(frozen=True)
class Trial:
    name: str
    path: Path
    index: int
    identity: str


def token(name):
    require(isinstance(name, str) and re.fullmatch(r"[a-zA-Z0-9][-a-zA-Z0-9_.]*", name),
            f"invalid job name {name!r}")
    return name


class Journal:
    """Replay transitions in writer order. Schedule by dependencies, never completion order."""
    def __init__(self, folder, context, tree, *, writing=False, repair=False):
        self.folder = canonical(folder)
        self.tree = tree
        self.writing = writing
        self.repair = repair
        self.seq, self.head = 0, key(context)
        self.events = self.folder / "events"
        self.jobs = self.folder / "jobs"
        self.counts = Counter()
        self.history = Counter()
        self.scheduling = []
        self.finished = {}
        self.open = {}
        self.valid = {}
        self.seen = set()
        self.cache = Counter()
        self.publish_s = 0.0
        self.poisoned = False
        if writing:
            self.events.mkdir(exist_ok=True)
            self.jobs.mkdir(exist_ok=True)
        canonical(self.events)
        canonical(self.jobs)
        for path in sorted(self.events.iterdir()):
            if re.fullmatch(r"\.writing-[a-f0-9]{32}", path.name) and path.is_file() and not path.is_symlink():
                continue
            require(path == self.event_path(), "missing, extra or unordered receipt")
            self.apply(read(path))
        if self.open:
            require(writing, "interrupted work requires resume")
            for trial in list(self.open.values()):
                self.finish(trial, "interrupted", {"reason": "no committed exit"})
        self.inventory()

    def event_path(self):
        return self.events / f"{self.seq:08d}.json"

    def trial(self, name, index, identity):
        return Trial(name, self.jobs / f"{token(name)}.{index:04d}", index, identity)

    def snapshot(self, trial):
        path = canonical(trial.path)
        # A crash can precede the mkdir or the first output file.
        if not path.exists() or (path.is_dir() and not any(path.iterdir())):
            return None
        return self.tree.snapshot(path)

    def inventory(self):
        expected = {self.trial(k, i, "").path for k, n in self.counts.items() for i in range(n)}
        for p in self.jobs.iterdir():
            require(p in expected and p.is_dir() and not p.is_symlink(), f"untracked job {p}")

    def apply(self, event):
        require(set(event) == {"prev", "time_ns", "kind", "data"} and event["prev"] == self.head
                and type(event["time_ns"]) is int and event["time_ns"] > 0, "broken checkpoint chain")
        kind, d = event["kind"], event["data"]
        if kind == "pool":
            self.scheduling.append(d)
        else:
            name = token(d["name"])
            index = d["index"]
            require(type(index) is int and index >= 0 and re.fullmatch("[0-9a-f]{64}", d["identity"]),
                    "bad attempt identity")
            trial = self.trial(name, index, d["identity"])
            if kind == "begin":
                require(name not in self.open and name not in self.valid and index == self.counts[name],
                        "duplicate or skipped attempt")
                self.open[name] = trial
                self.counts[name] += 1
            elif kind == "invalidate":
                require(name in self.valid and trial == self.valid[name][0] and
                        d["previous"] == key(self.valid[name][1]) and d["reason"] in ("artifact", "dependency"),
                        "invalid revocation")
                same(self.snapshot(trial), d["observed"], f"superseded attempt {name}")
                del self.valid[name]
            else:
                require(kind in ("ok", "failed", "interrupted") and self.open.get(name) == trial,
                        "orphan or conflicting completion")
                del self.open[name]
                require(isinstance(d["result"], dict), "missing outcome")
                self.finished[name, index] = dict(kind=kind, result=d["result"])
                if kind == "ok":
                    require(d["seal"] is not None, "empty success")
                    self.valid[name] = trial, d
                else:
                    same(self.snapshot(trial), d["seal"], f"retained failure {name}")
        self.history[kind] += 1
        self.seq += 1
        self.head = key(event)

    def append(self, kind, **data):
        require(self.writing, "read-only evidence")
        require(not self.poisoned, "uncertain publication, reopen the journal")
        started = time.monotonic()
        event = dict(prev=self.head, time_ns=time.time_ns(), kind=kind, data=data)
        path = self.event_path()
        # A failed link or fsync can leave the in-memory and durable heads
        # different. Only a new reader can decide which event made it.
        self.poisoned = True
        self.apply(event)
        publish(path, event)
        self.poisoned = False
        self.publish_s += time.monotonic() - started

    def lookup(self, name, inputs):
        """Only an already verified exact job of this run may be a hit."""
        token(name)
        require(name not in self.seen and name not in self.open, f"repeated request {name}")
        self.seen.add(name)
        identity = key(inputs)
        if name in self.valid:
            trial, record = self.valid[name]
            reason = ("dependency" if trial.identity != identity else
                      "artifact" if self.snapshot(trial) != record["seal"] else None)
            if reason is None:
                self.cache["hits"] += 1
                return trial, record["result"]
            require(self.repair and self.writing, f"stale {reason} checkpoint {name}")
            self.append("invalidate", name=name, index=trial.index, identity=trial.identity,
                        previous=key(record), reason=reason, observed=self.snapshot(trial))
            self.cache[reason] += 1
        require(self.writing, f"missing successful job {name}")
        trial = self.trial(name, self.counts[name], identity)
        self.append("begin", name=name, index=trial.index, identity=identity)
        trial.path.mkdir()
        self.cache["misses"] += 1
        return trial, None

    def finish(self, trial, status, result):
        require(status in ("ok", "failed", "interrupted"), "unknown job disposition")
        self.append(status, name=trial.name, index=trial.index, identity=trial.identity,
                    result=result, seal=self.snapshot(trial))

    def certificate(self, name):
        require(name in self.seen and name in self.valid, f"unverified dependency {name}")
        return key(self.valid[name][1])

    def check_complete(self):
        require(not self.poisoned and not self.open and self.seen == set(self.valid) == set(self.counts),
                "unconsumed, missing or interrupted jobs")
        self.inventory()
