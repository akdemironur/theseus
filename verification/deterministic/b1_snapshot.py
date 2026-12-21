"""B1 source roster. Separate Git planning from the pre-build disk comparison."""
import argparse
from hashlib import new, sha256
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[2]
SELF = "verification/deterministic/b1_snapshot.py"
SCHEMA = "theseus.b1-source/1"
MAX_FILES, MAX_FILE, MAX_TOTAL = 50_000, 64 << 20, 512 << 20
VERSION = "docs/LogicVersion.sha256"
POLICIES = {
    "verification/deterministic/matrix/plan.json": "3be08a162ac4c81660537a387d71e974cb8b8189be70f120243e752a769a293d",
    "verification/deterministic/panel/direct-v1.json": "1ff15aac6de8fd6f4553a1734cf3a3cf1862a7f14cdcf9f2c8a0508e7ab73394",
}
CLIENT = ["tests/framework/transfer/" + m + ".lean" for m in ("PublicCalls", "PublicEntry", "PublicTrace")]
CLIENT_PIN = "458857079bc06396e27ff8b1980b789a012b6913ea31447d4182a4a0690d6caf"
LOGIC_ROOTS = {"Main.lean", "Theseus/Framework.lean", "scripts/check.sh", "scripts/audit.py",
               "verification/SurfaceFixtures.tsv", "verification/framework-v3.json", "tests/Audit.lean",
               "tests/LogicInterface.lean", "tests/LogicClients.lean", "tests/LogicDependencies.lean"}
REQUIRED = {
    SELF, VERSION, *LOGIC_ROOTS, *POLICIES, *CLIENT, "Theseus.lean", "lakefile.toml", "lake-manifest.json",
    "lean-toolchain", "scripts/framework_snapshot.py", "scripts/SourcePackage.lean", "fuzz/ProofAudit.lean",
    *("verification/deterministic/" + p for p in (
        "applications/applications.json", "development/catalog.py", "matrix/capabilities.py",
        "development/driver.py", "development/phases.py", "development/workflow.py", "tutorial/README.md",
        "transfer/selection.py", "packages/A.json", "packages/B.json", "packages/Both.json")),
}


def need(ok, reason):
    if not ok:
        raise ValueError(reason)


def encoded(record):
    return json.dumps(record, sort_keys=True, ensure_ascii=True, separators=(",", ":"),
                      allow_nan=False).encode("ascii") + b"\n"


def git(*args, data=b""):
    env = dict(PATH="/usr/bin:/bin", LC_ALL="C", GIT_CONFIG_GLOBAL=os.devnull,
               GIT_CONFIG_NOSYSTEM="1", GIT_NO_REPLACE_OBJECTS="1",
               GIT_NO_LAZY_FETCH="1", GIT_ALLOW_PROTOCOL="", GIT_TERMINAL_PROMPT="0")
    cmd = ["/usr/bin/git", "--no-optional-locks", "-c", "core.fsmonitor=false", *args]
    result = subprocess.run(cmd, cwd=ROOT, env=env, input=data, capture_output=True, timeout=120)
    need(result.returncode == 0 and not result.stderr, f"Git failure in {args[0]}")
    return result.stdout


def head():
    need(git("rev-parse", "--show-toplevel") == os.fsencode(ROOT) + b"\n", "wrong Git root")
    lines = git("rev-parse", "HEAD", "HEAD^{tree}").decode("ascii").splitlines()
    need(len(lines) == 2 and len(lines[0]) == len(lines[1]) and
         all(re.fullmatch("[0-9a-f]{40}|[0-9a-f]{64}", oid) for oid in lines), "invalid Git identity")
    return tuple(lines)


def tree_entries(tree):
    raw = git("ls-tree", "-r", "-z", "-l", "--full-tree", tree)
    need(raw.endswith(b"\0") and 0 < raw.count(b"\0") <= MAX_FILES, "invalid Git listing")
    files, total = {}, 0
    for row in raw[:-1].split(b"\0"):
        meta, path = row.decode("utf8").split("\t", 1)
        mode, kind, blob, size = meta.split()
        parts = path.split("/")
        need(len(path.encode("utf8")) <= 4096 and len(parts) <= 128 and path.isprintable() and
             "\\" not in path and not {"", ".", "..", ".git"}.intersection(parts) and
             path not in files, f"invalid or duplicate path {path!r}")
        need(mode in ("100644", "100755") and kind == "blob" and len(blob) == len(tree)
             and re.fullmatch("[0-9a-f]+", blob), f"invalid tree member {path}")
        length = int(size)
        total += length
        need(0 <= length <= MAX_FILE and total <= MAX_TOTAL, "source size bound")
        files[path] = dict(mode=mode, blob=blob, bytes=length)
    need(REQUIRED <= files.keys(), f"missing B1 roots {sorted(REQUIRED - files.keys())}")
    need(not any(str(d) in files for p in files for d in Path(p).parents), "ambiguous directory")
    return dict(sorted(files.items()))


def bind_blobs(files):
    """Read raw Git blobs with no working tree conversions. Deduplicate only the I/O."""
    sizes, hashes = {}, {}
    for row in files.values():
        oid, size = row["blob"], row["bytes"]
        need(sizes.setdefault(oid, size) == size, "inconsistent blob size")
    batch, total, manifest = [], 0, None
    for i, (oid, size) in enumerate(sizes.items(), 1):
        batch.append(oid)
        total += size
        if total < (8 << 20) and len(batch) < 512 and i != len(sizes):
            continue
        raw = git("cat-file", "--batch", data=("".join(b + "\n" for b in batch)).encode("ascii"))
        pos = 0
        for blob in batch:
            header = f"{blob} blob {sizes[blob]}\n".encode("ascii")
            need(raw.startswith(header, pos), "invalid blob response")
            start = pos + len(header)
            pos = start + sizes[blob]
            need(raw[pos:pos+1] == b"\n", "truncated blob")
            data = raw[start:pos]
            h = new("sha1" if len(blob) == 40 else "sha256", usedforsecurity=False)
            h.update(f"blob {len(data)}\0".encode("ascii"))
            h.update(data)
            need(h.hexdigest() == blob, "Git blob identity")
            hashes[blob] = sha256(data).hexdigest()
            if blob == files[VERSION]["blob"]:
                manifest = data
            pos += 1
        need(pos == len(raw), "extra blob response")
        batch, total = [], 0
    for row in files.values():
        row["sha256"] = hashes[row["blob"]]
    return manifest


def check_sources(files, manifest):
    """Compare the public policy, sealed client and version list against Git objects."""
    for path, pin in POLICIES.items():
        need(files[path]["sha256"] == pin, "public policy " + path)
    client = "".join(f"{files[path]['sha256']}  {path}\n" for path in CLIENT).encode()
    need(sha256(client).hexdigest() == CLIENT_PIN, "public client script")
    paths = []
    need(manifest and manifest.endswith(b"\n"), "missing logic version list")
    for line in manifest[:-1].decode("utf8").split("\n"):
        digest, sep, path = line.partition("  ")
        need(sep and path != VERSION and path in files and files[path]["sha256"] == digest,
             "logic version entry " + path)
        need(not paths or paths[-1] < path, "logic version order or duplicate")
        paths.append(path)
    need(LOGIC_ROOTS.issubset(paths), "missing logic version roots")
    return dict(logicEntries=len(paths), publicPolicies=POLICIES, publicClient=CLIENT_PIN)


def regular(path, limit):
    st = path.lstat()
    need(stat.S_ISREG(st.st_mode) and st.st_nlink == 1 and st.st_size <= limit,
         f"indirect, oversized or special file {path}")
    with os.fdopen(os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK), "rb") as stream:
        need(os.path.samestat(os.fstat(stream.fileno()), st), f"replaced file {path}")
        data = stream.read(limit + 1)
    after = path.lstat()
    need(len(data) == st.st_size and os.path.samestat(st, after) and st.st_ctime_ns == after.st_ctime_ns,
         f"changed file {path}")
    return data, stat.S_IMODE(st.st_mode)


def disk(files):
    expected = b"".join(f"{r['mode']} {r['blob']} 0\t{p}\0".encode("utf8") for p, r in files.items())
    need(git("ls-files", "--stage", "-z") == expected, "index differs from the commit")
    dirs = {str(d) for name in files for d in Path(name).parents if d.name}
    pending, modes = [ROOT], {}
    while pending:
        for path in pending.pop().iterdir():
            name = path.relative_to(ROOT).as_posix()
            if name == ".git":
                need(not path.is_symlink() and (path.is_file() or path.is_dir()), "indirect Git metadata")
            elif name in dirs:
                need(not path.is_symlink() and path.is_dir(), f"invalid directory {name}")
                pending.append(path)
            else:
                need(name in files, f"extra checkout entry {name}")
                row = files[name]
                data, mode = regular(path, row["bytes"])
                valid_execute = bool(mode & 0o100) if row["mode"] == "100755" else not mode & 0o111
                need(not mode & 0o7000 and valid_execute, f"file mode {name}")
                need(sha256(data).hexdigest() == row["sha256"], f"file content {name}")
                modes[name] = format(mode, "04o")
    need(modes.keys() == files.keys(), f"missing checkout entries {sorted(files.keys() - modes.keys())}")
    return modes


def roster(compare_disk):
    revision, tree = head()
    files = tree_entries(tree)
    checks = check_sources(files, bind_blobs(files))
    source = dict(commit=revision, tree=tree, files=files)
    result = dict(schema=SCHEMA, kind="git-objects", source=source, count=len(files), checks=checks,
                  sourceSha256=sha256(encoded(source)).hexdigest())
    if compare_disk:
        result.update(kind="prebuild-disk", permissions=disk(files))
    need(head() == (revision, tree), "changed Git identity")
    return result


def receipt(action, path):
    need(action in ("write", "check") and path.is_absolute() and path.resolve() == path
         and not path.is_relative_to(ROOT) and path.parent.is_dir(), "direct external receipt required")
    record = encoded(roster(True))
    if action == "write":
        with path.open("xb") as f:
            f.write(record)
    else:
        data, _ = regular(path, len(record))
        need(data == record, "receipt differs from disk comparison")
    return sha256(record).hexdigest()


def main():
    need(sys.flags.isolated and sys.dont_write_bytecode, "use python3 -IB")
    need(Path.cwd() == ROOT and Path(__file__).absolute() == ROOT / SELF, "run at the project root")
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    actions = parser.add_subparsers(dest="action", required=True)
    actions.add_parser("plan")
    for key in ("write", "check"):
        actions.add_parser(key).add_argument("receipt", type=Path)
    args = parser.parse_args()
    if args.action == "plan":
        sys.stdout.buffer.write(encoded(roster(False)))
    else:
        print(receipt(args.action, args.receipt))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.SubprocessError, RuntimeError) as exc:
        sys.exit(f"B1 source roster failed: {exc}")
