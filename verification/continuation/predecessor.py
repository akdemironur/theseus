"""Frozen schema-3 compatibility boundary for the opt-in continuation."""
from contextlib import contextmanager
import fcntl
import hashlib
import json
from pathlib import Path
import sys

REVISION = "527c5657f0aff3b2dd33bf4f2e20e8fc4098486f"
# SHA-256 of the sorted sha256sum records of every file in the exact Git export.
EXPORT = "2e747205c57a769b0d58059b6f6d3e82a755d588c2963caaf129f8f319f5bb9a"
BOUNDARY = "fresh"
COUNT = 38
STAGES = 66


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def encode(data):
    return json.dumps(data, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()


def key(data):
    return hashlib.sha256(encode(data)).hexdigest()


def same(left, right, what):
    require(encode(left) == encode(right), f"changed {what}")


def canonical(path):
    path = Path(path).absolute()
    require(path == path.resolve() and not path.is_symlink(), f"indirect path {path}")
    return path


def digest(path):
    require(path.is_file() and not path.is_symlink(), f"missing or indirect file {path}")
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def read(path):
    def unique(fields):
        obj = dict(fields)
        require(len(obj) == len(fields), f"duplicate JSON field {path}")
        return obj
    require(path.is_file() and not path.is_symlink(), f"missing or indirect data {path}")
    data = json.loads(path.read_bytes(), object_pairs_hook=unique)
    encode(data)  # reject nonfinite numbers
    return data


@contextmanager
def lock(path, *, create=False):
    path = canonical(path)
    with path.open("a" if create else "rb") as stream:
        fcntl.flock(stream, fcntl.LOCK_EX | fcntl.LOCK_NB)
        # Close rather than explicitly unlocking. A worker can still hold a
        # copy of this open file description after a coordinator failure.
        yield stream.fileno()


def export_digest(reader):
    h = hashlib.sha256()
    for f in sorted(reader.rglob("*"), key=lambda p: str(p.relative_to(reader)).encode()):
        require(not f.is_symlink(), f"indirect reader {f}")
        if f.is_dir():
            continue
        h.update(f"{digest(f)}  ./{f.relative_to(reader)}\n".encode())
    return h.hexdigest()


def load(reader):
    """Only load a trusted export, never a script named by an evidence file."""
    reader = canonical(reader)
    require(sys.dont_write_bytecode and sys.flags.isolated, "invoke Python with -I -B")
    require(export_digest(reader) == EXPORT, "wrong original reader export")
    sys.path.insert(0, str(reader / "scripts"))
    import framework_accept as driver
    require(driver.HERE == reader, "old reader already loaded from another path")
    driver.validate_readers(reader)
    return driver


def modes(plan):
    """Preserve stage order. Group parallelism is confined to independent checks."""
    stages = plan.STAGES
    require(len(stages) == len(set(stages)) == STAGES and stages[COUNT-1] == BOUNDARY
            and not plan.PENDING, "unexpected predecessor boundary")
    out = dict.fromkeys(stages[:COUNT], "checked serial evidence")
    suffix = {**{"replay-" + k: "isolated cases" for k in plan.REPLAY},
              "aggregate": "isolated fresh root",
              **{"fresh-replay-" + k: "isolated cases" for k in plan.GROUPS},
              "fresh-aggregate": "isolated fresh root",
              **{"extension-" + k: "isolated selector group" for k in plan.EXTENSIONS},
              "tables": "regenerated reports"}
    require(list(suffix) == stages[COUNT:], "unmapped or reordered successor stage")
    return dict(out, **suffix)


def mapping(driver, work, state):
    """Summarize an already validated prefix. A dependency is conservative.

    Historical stages name their complete preceding prefix by a cumulative
    digest. Commands include the effective overrides as well as both cwd
    and arguments. The candidate, all three exports, toolchain, environment
    and the final build snapshots are inseparable for this version.
    """
    labels = modes(driver.plan)
    original = dict(checkout=str(work), reader=str(driver.HERE), export=EXPORT,
                    ledger=digest(work / "ledger.json"),
                    readers={p: digest(driver.HERE / p) for p in sorted(set(driver.DRIVERS))},
                    header={k: v for k, v in state.items() if k != "attempts"})
    chain = key(original)
    jobs = {}
    for row in state["attempts"]:
        k = row["stage"]
        if row["status"] == "ok":
            jobs[k] = dict(category=2, path=row["path"], requires=chain, seal=row["seal"],
                           inputs=key([dict(argv=c["argv"], cwd=c["cwd"], settings=c["settings"])
                                       for c in row["commands"]]),
                           commands=key(row["commands"]), outcome=key(row["result"]),
                           serial_command_s=sum(c["wall_s"] for c in row["commands"]))
        chain = key([chain, row])
    require(list(jobs) == list(labels)[:COUNT], "prefix must end at fresh")
    return dict(original=original, stages=jobs, modes=labels, predecessor=chain,
                failed=[r["path"] for r in state["attempts"] if r["status"] == "failed"])


def validate(driver, work):
    """Caller holds the predecessor lock. Use the original checker in read-only mode."""
    work = canonical(work)
    ledger = work / "ledger.json"
    before = digest(ledger)
    state = read(ledger)
    require(state["revision"] == REVISION, "wrong verification revision")
    require(not any(a["status"] == "running" for a in state["attempts"]),
            "unresolved serial interruption, use original recovery first")
    # This is the check --through fresh path, including all failed evidence seals.
    status = driver.run(work, state, driver.Tree(), BOUNDARY, True)
    require(status == 0 and before == digest(ledger), "predecessor changed during validation")
    link = mapping(driver, work, state)
    return link, {k: work / item["path"] for k, item in link["stages"].items()}
