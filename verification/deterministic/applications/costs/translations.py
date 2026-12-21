"""Native sources of public Lean inputs. Emit only commands, never execute them."""
import json
from pathlib import Path
import re
import shlex
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from bindings import INPUT, ROOT, count, require

TABLE = HERE / "translations.json"
PIN = "a4d496da844af3e27abfbfcf2fa54ecca0b779b312f7648d3f39c9153a9c5ced"
FIXTURES = "Theseus/Logic/Programs.lean"


def load():
    raw = TABLE.read_bytes()
    require(count.digest(raw) == PIN, "reviewed translations changed")
    data = json.loads(raw)
    for p, digest in data["sources"].items():
        src = ROOT / p
        require(src.resolve() == src and count.digest(src.read_bytes()) == digest, "source drift " + p)
    return data


def closure(source, flags, root=ROOT):
    """Resolve the reviewed fragment of local includes in native order."""
    def values(k):
        return [flags[i+1] for i, t in enumerate(flags) if t == k]

    paths, edges = [], []

    def visit(p):
        if p in paths:
            return
        path = root / p
        require(path.is_file() and path.resolve() == path and path.is_relative_to(root), "indirect " + p)
        paths.append(p)
        text = path.read_text()
        require("\\\n" not in text and "/*" not in text and 'R"' not in text, "outside literal fragment " + p)
        for index, line in enumerate(text.splitlines(), 1):
            line = line.split("//", 1)[0].strip()
            if not line.startswith("#") or line == "#pragma once":
                continue
            m = re.fullmatch(r'#\s*include\s*"([\w./-]+)"', line)
            require(m and ".." not in Path(m[1]).parts and not m[1].startswith("/"), "nonliteral " + p)
            dirs = [str(Path(p).parent), *values("--include")]
            chosen = next((str(Path(d) / m[1]) for d in dirs if (root / d / m[1]).is_file()), None)
            require(chosen, "unresolved " + p + " " + line)
            edges.append(dict(source=p, line=index, spelling=m[1], resolved=chosen))
            visit(chosen)

    visit(source)
    for linked in values("--link"):
        require(len(paths) > 1 and paths[1] == linked, "wrong header " + source)
    for selection in values("--instantiate"):
        visit(selection)
    return paths, edges


def verify(path, unit, pins):
    _, name, files, flags, digest = unit
    require(path.is_file() and path == path.resolve(), "missing or indirect " + name)
    raw = path.read_bytes()
    text = raw.decode()
    require(re.findall(r"^def (\S+) : Theseus.Program :=$", text, re.M) == [name], "definition " + name)
    require(re.findall(r"^def (\S+) : Theseus.Declarations ", text, re.M) ==
            ([name + "_declarations"] if "--declarations" in flags else []), "declarations " + name)
    markers = re.findall(r"^-- (\S+) SHA256 ([a-f0-9]{64})$", text[:4096], re.M)
    if flags:
        require(markers and markers[0][0] == "Declarations" and
                markers[1:] == [(f, pins[f]) for f in files], "headers " + name)
    else:
        require(markers == [("Source", pins[files[0]])] and len(files) == 1, "source " + name)
    require(count.digest(raw) == digest, "translation drift " + name)


def inventory(generated, units):
    """Require a real directory with exactly the reviewed native outputs."""
    require(generated.is_absolute() and generated.is_dir() and generated == generated.resolve(strict=True),
            "indirect input directory")
    expected = {Path(unit[0]) for unit in units}
    parents = {parent for p in expected for parent in p.parents}
    require(len(expected) == len(units) and
            all(not p.is_absolute() and ".." not in p.parts for p in expected), "invalid output names")
    found, pending = set(), [generated]
    while pending:
        for path in sorted(pending.pop().iterdir()):
            rel = path.relative_to(generated)
            require(not path.is_symlink(), "indirect output " + str(rel))
            if path.is_dir():
                require(rel in parents, "extra directory " + str(rel))
                pending.append(path)
            else:
                require(path.is_file() and rel in expected, "extra output " + str(rel))
                found.add(rel)
    require(found == expected, "missing output " + str(sorted(expected - found)))


def sources(generated):
    table = load()
    inventory(generated, table["units"])
    bindings, inputs, emitted = {}, table["sources"], set()
    for key, base in (("existing", ROOT), ("units", generated)):
        for unit in table[key]:
            p, name, files, flags, pin = unit
            verify(base / p, unit, inputs)
            paths, edges = closure(files[0], flags)
            require(paths == files, "input order " + p)
            if key == "units":
                emitted.add(p)
                p = INPUT + p
            require(p not in bindings, "duplicate role")
            bindings[p] = dict(definition=name, files=files, includes=edges, sha256=pin)
    f = table["fixtures"]
    require(re.findall(r"Translation of `([^`]+)`\.", (ROOT / FIXTURES).read_text()) == f
            and all(closure(p, []) == ([p], []) for p in f), "logic origins")
    bindings[FIXTURES] = dict(files=f, includes=[], sha256=count.digest((ROOT / FIXTURES).read_bytes()))
    require(len(bindings) == 45 and len(emitted) == 21 and
            {p for b in bindings.values() for p in b["files"]} == set(inputs), "native coverage")
    return bindings, inputs, emitted


def commands(target, units):
    for p, name, files, flags, _ in units:
        argv = [".lake/build/bin/theseus", "import", files[0], str(target / p), "--name", name, *flags]
        yield [*argv, "--write"]
        yield argv


if __name__ == "__main__":
    arg, = sys.argv[1:]
    target = Path(arg).absolute()
    require(target == target.resolve() and not target.is_symlink(), "indirect target")
    require(not target.exists(), "choose an unused output directory")
    data = load()
    print("set -eu")
    print(shlex.join(["mkdir", str(target)]))
    for directory in sorted({str((target / u[0]).parent) for u in data["units"]}):
        print(shlex.join(["mkdir", directory]))
    for argv in commands(target, data["units"]):
        print(shlex.join(argv))
