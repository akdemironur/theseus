"""Process-free authentication of a supervised incremental edit support inventory.

All paths and expected identities come from the approved dispatcher. Never
take them from a submitted receipt. This reader makes no build or credit claim.
"""
from dataclasses import dataclass
from hashlib import file_digest, sha256
import json
import os
from pathlib import Path
import re
import stat
from types import MappingProxyType


SCHEMA = "theseus.b1-edit-origin/1"
LEAN = "leanprover/lean4:v4.37.1"
LIB = Path(".lake/build/lib/lean")
CLI = ".lake/build/bin/theseus"
PACKAGES = {"Iris": ("iris", "Iris"), "Batteries": ("batteries", None), "Qq": ("Qq", None)}
COMPANIONS = (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig")
PREFIX = b"olean\x04\x014.37.1\0"
IDENT = r"[A-Za-z0-9_']+"
MODULE = re.compile(IDENT + r"(?:\." + IDENT + r")*")
UMBRELLA = "TrialImports"


def need(ok, message):
    if not ok:
        raise ValueError(message)


def encode(value):
    """Canonical B1 snapshot encoding, including LF."""
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("ascii") + b"\n"


def pin(value):
    need(isinstance(value, str) and re.fullmatch("[0-9a-f]{64}", value), "invalid SHA-256")
    return value


def direct(path):
    need(isinstance(path, Path) and path.is_absolute() and path.resolve(strict=True) == path
         and not re.search(r"[:\\\s]", str(path)), "indirect or invalid path " + str(path))
    return path


def digest(path, *, executable=False, olean=False):
    status = direct(path).lstat()
    need(stat.S_ISREG(status.st_mode) and status.st_nlink == 1 and not status.st_mode & 0o7000,
         "special or aliased input " + str(path))
    need(not executable or os.access(path, os.X_OK), "not executable " + str(path))
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    with os.fdopen(fd, "rb") as stream:
        need(os.path.samestat(status, os.fstat(fd)), "replaced input")
        if olean:
            need(stream.read(len(PREFIX)) == PREFIX, "object format " + str(path))
            stream.seek(0)
        result = file_digest(stream, "sha256").hexdigest()
    after = path.lstat()
    need(os.path.samestat(status, after) and status.st_ctime_ns == after.st_ctime_ns,
         "input changed during read")
    return result


def files(root):
    """Include every file, even a new sidecar with an unfamiliar suffix."""
    need(direct(root).is_dir(), "missing library " + str(root))
    found, todo = {}, [root]
    while todo:
        for p in todo.pop().iterdir():
            need(not p.is_symlink(), "indirect library entry " + str(p))
            if p.is_dir():
                todo.append(p)
            else:
                found[p.relative_to(root).as_posix()] = digest(p, olean=p.suffix == ".olean")
    need(any(n.endswith(".olean") for n in found), "empty library " + str(root))
    return found


@dataclass(frozen=True)
class Request:
    """Trusted supervisor data, including two independently authorized receipt digests."""
    review: str
    seed: str
    build: str
    completed_ns: int
    project: Path
    prefix: Path
    python: Path
    clang: Path


def roots_for(r):
    root, prefix = direct(r.project), direct(r.prefix)
    need(not root.is_relative_to(prefix) and not prefix.is_relative_to(root), "overlapping roots")
    paths = {"Theseus": root / LIB}
    for ns in ("Batteries", "Qq", "Iris"):
        name, sub = PACKAGES[ns]
        paths[ns] = root / ".lake/packages" / name / (sub or "") / LIB
    paths["system"] = prefix / "lib/lean"
    return paths


def tool(path):
    # Clang and the Python entry point may be symlinks. Pin both names.
    need(isinstance(path, Path) and path.is_absolute() and ".." not in path.parts, "tool path")
    resolved = path.resolve(strict=True)
    return dict(path=str(path), resolved=str(resolved), sha256=digest(resolved, executable=True))


def describe(src, request, inputs):
    """Reconstruct the canonical receipt entirely from the independently approved inputs."""
    r = request
    roots = roots_for(r)
    need(type(r.completed_ns) is int and r.completed_ns > 0, "invalid completion")
    need(re.fullmatch("[0-9a-f]{40}|[0-9a-f]{64}", src["commit"])
         and re.fullmatch("[0-9a-f]+", src["tree"]) and len(src["commit"]) == len(src["tree"]),
         "revision")
    names = {f for f in src["files"] if f.startswith("Theseus/") and f.endswith(".lean")}
    need(names, "empty project")
    names.update(("Main.lean", "Theseus.lean"))
    project_objects = {p.removesuffix(".lean") + ".olean" for p in names}
    names.update(("lean-toolchain", "lake-manifest.json", "lakefile.toml"))
    inputs = sorted(inputs)
    need(len(inputs) == len(set(inputs)), "duplicate approved input")
    names.update(inputs)
    sources = {}
    for name in sorted(names):
        rel = Path(name)
        need(not rel.is_absolute() and ".." not in rel.parts and name == rel.as_posix()
             and name in src["files"], "unreviewed input " + name)
        path = r.project / name
        info = src["files"][name]
        mode = path.lstat().st_mode
        value = digest(path)
        need(info["sha256"] == value and info["bytes"] == path.stat().st_size and
             (info["mode"] == "100755" and mode & 0o100 or
              info["mode"] == "100644" and not mode & 0o111), "source drift " + name)
        sources[name] = value
    need((r.project / "lean-toolchain").read_text().strip() == LEAN
         and r.prefix.name == LEAN.replace("/", "--").replace(":", "---"), "toolchain")
    manifest = json.loads((r.project / "lake-manifest.json").read_bytes())
    expected = dict(PACKAGES.values())
    need(manifest["packagesDir"] == ".lake/packages" and len(manifest["packages"]) == len(expected)
         and {d["name"]:d["subDir"] for d in manifest["packages"]} == expected, "dependency roots")
    paths = {"theseus": r.project / CLI, "python": r.python, "clang++-22": r.clang,
             **{name:r.prefix / "bin" / name for name in ("lean", "lake", "leanchecker")}}
    tools = {name:tool(p) for name,p in paths.items()}
    for name in ("theseus", "lean", "lake", "leanchecker"):
        need(tools[name]["path"] == tools[name]["resolved"], "indirect tool " + name)
    libs = {origin:files(root) for origin,root in roots.items()}
    need({n for n in libs["Theseus"] if n.endswith(".olean")} == project_objects,
         "project object coverage")
    owners = {}
    for origin, table in libs.items():
        for name in table:
            if name.endswith(".olean"):
                ns = name[:-6].split("/")[0]
                need(name not in owners and (ns not in roots or ns == origin),
                     "shadowed module " + name)
                owners[name] = origin
            if name.endswith(COMPANIONS[1:]):
                first = next(s for s in COMPANIONS[1:] if name.endswith(s))
                need(name.removesuffix(first)+".olean" in table, "orphan companion " + name)
    need("Init.olean" in libs["system"], "missing system Init")
    return dict(schema=SCHEMA, review=pin(r.review), seed=pin(r.seed), build=pin(r.build),
                completedNs=r.completed_ns, revision=src["commit"], tree=src["tree"],
                sourceSha256=sha256(encode(src)).hexdigest(), project=str(r.project), prefix=str(r.prefix),
                roots={name:str(path) for name,path in roots.items()}, tools=tools,
                inputs=inputs, sources=sources, libraries=libs)


def verify(receipt, expected_pin, src, request, inputs, *, before_ns):
    """Check before the first prerequisite use. The caller enforces the immutable handoff."""
    need(type(before_ns) is int and type(request.completed_ns) is int
         and 0 < request.completed_ns <= before_ns, "late support")
    need(digest(receipt) == pin(expected_pin), "untrusted origin receipt")
    for path in (request.project, request.prefix):
        need(not receipt.is_relative_to(path), "origin receipt inside input root")
    record = describe(src, request, inputs)
    need(sha256(encode(record)).hexdigest() == expected_pin and digest(receipt) == expected_pin,
         "origin mismatch")
    return Inventory(expected_pin, record)


class Inventory:
    """In-memory result of verify, never reconstructed from submitted JSON."""

    def __init__(self, stamp, record):
        self.pin = stamp
        self.roots = MappingProxyType({k: Path(v) for k,v in record["roots"].items()})
        self.tools = MappingProxyType({k: MappingProxyType(v) for k,v in record["tools"].items()})
        self.libraries = MappingProxyType({k: MappingProxyType(v) for k,v in record["libraries"].items()})
        self.sources = MappingProxyType(record["sources"])
        self.inputs = MappingProxyType({
            **{str(Path(record["project"])/name): self.sources[name] for name in record["inputs"]},
            **{self.tools[n]["path"]: self.tools[n]["sha256"]
               for n in ("theseus", "lean", "leanchecker", "lake")},
        })

    def prerequisites(self, roots, inputs, *, excluded):
        """Before prepare, check the ordered import path and baseline.prerequisites() pins."""
        need(list(roots.items()) == list(self.roots.items()), "search path")
        need(self.inputs == inputs, "preparation inputs")
        for name in excluded:
            need(MODULE.fullmatch(name) and all(name.replace(".", "/") + ".olean" not in table
                 for table in self.libraries.values()), "unexpected prior module " + name)

    def require_tool(self, name, path):
        need(name in self.tools and tool(path) == self.tools[name], "different tool " + name)
        return self.tools[name]["sha256"]

    def require_file(self, origin, path):
        need(origin in self.roots and path.is_relative_to(self.roots[origin]), "wrong origin")
        rel = path.relative_to(self.roots[origin]).as_posix()
        expected = self.libraries[origin].get(rel)
        need(expected is not None and digest(path) == expected, "changed dependency " + rel)
        return expected

    def closure(self, raw, log_pin, *, local, built, staged, blocked):
        """Authenticate an approved ReplayInventory --closure log and its support.json.

        built contains flat filenames and hashes of every local object and companion
        from this preparation. staged contains the rows copied to original/LIB.
        Neither local nor staged names may choose a library root.
        """
        need(sha256(raw).hexdigest() == pin(log_pin), "changed closure log")
        need(raw.endswith(b"\n") and b"\r" not in raw, "closure framing")
        need(all(not local.is_relative_to(p) and not p.is_relative_to(local)
                 for p in self.roots.values()), "overlapping local objects")
        need(files(local) == built, "different local objects")
        modules = {n[:-6] for n in built if n.endswith(".olean")}
        need(set(built) <= {m + ext for m in modules for ext in COMPANIONS}, "unowned local file")
        need(UMBRELLA in modules and all(re.fullmatch(IDENT, m) and m not in self.roots
             and all(m+".olean" not in table for table in self.libraries.values())
             for m in modules), "local shadow")
        expected, system, seen = {}, {}, set()
        for line in raw[:-1].decode("utf8").split("\n"):
            mod, name = line.split("\t")
            need(MODULE.fullmatch(mod) and mod not in seen and mod not in blocked, "closure name " + mod)
            seen.add(mod)
            ns = mod.partition(".")[0]
            origin = "local" if mod in modules else ns if ns in self.roots else "system"
            root = local if origin == "local" else self.roots[origin]
            table = built if origin == "local" else self.libraries[origin]
            stem = mod.replace(".", "/")
            need(name == str(root / (stem+".olean")) and stem+".olean" in table, "closure path " + mod)
            for suffix in COMPANIONS:
                rel = stem + suffix
                path = root / rel
                need(os.path.lexists(path) == (rel in table), "companion drift " + rel)
                if rel not in table:
                    continue
                value = table[rel] if origin == "local" else self.require_file(origin, path)
                if origin == "system":
                    system[rel] = value
                elif mod != UMBRELLA:
                    expected[rel] = dict(path=origin + "/" + rel, sha256=value)
        need(modules <= seen and "Init" in seen, "incomplete closure")
        need(staged == expected, "staged dependency mismatch")
        return dict(origin=self.pin, closure=log_pin, modules=len(seen), system=system)
