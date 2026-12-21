"""Resolve public Lean source headers, preserving the two erase environments."""
from pathlib import Path
import subprocess
import os
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import count

ROOT = count.ROOT
require = count.require
VIEW = "tests/framework/views/"
CHOICES = {
    (VIEW + "ChainDescription.lean", 1): "Chain",
    (VIEW + "QueueDescription.lean", 1): "Queue",
    (VIEW + "ViewsAudit.lean", 4): "Unique",
}
ERASE = "tests/framework/ConditionsLoop.lean"
COMPARISON = ERASE + "@comparison"
PARENTS = {
    ("tests/framework/synthesis/PropagationCases.lean", 7): ERASE,
    ("tests/framework/invoke/Comparison.lean", 5): COMPARISON,
}
SCOPES = ("pair", "tree", "invoke")
INPUT = "generated/"
HEADERS = HERE / "Headers.lean"
SOURCE_SET = "09d55b6c61c4a513c36b945b1d450676845fa95dd07accf94e311465665c2d3c"
HEADER_PIN = "2da649121bec57d2e1a7d08670dd440814305b5e8b445b037d3519b2a8c2c176"


def physical(key):
    return ERASE if key == COMPARISON else key


def requests(files, generated):
    """Mirror flat module search and the generated role for each input."""
    require(generated.is_absolute() and generated.resolve() == generated, "generated path")
    out = []
    for key in sorted(set(files) | {COMPARISON}):
        path = physical(key)
        if not path.endswith(".lean"):
            continue
        visiting = path.startswith(VIEW)
        dirs = sorted(count.FLAT, key=lambda p: not (visiting and p == VIEW[:-1]))
        scope = "comparison" if key == COMPARISON else "propagation"
        roots = [str(ROOT), *(str(ROOT / p) for p in dirs),
                 *(str(generated / s) for s in (*SCOPES, scope))]
        src = generated / path[len(INPUT):] if path.startswith(INPUT) else ROOT / path
        require(src.is_file() and src == src.resolve(), "missing or indirect file " + path)
        out.append(dict(key=key, source=str(src), roots=roots))
    return out


def headers(queries, parse):
    require(count.digest(HEADERS.read_bytes()) == HEADER_PIN, "unexpected header reader")
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    for name in ("LEAN_PATH", "LEAN_SRC_PATH", "THESEUS_PROJECT"):
        env.pop(name, None)
    result = subprocess.run(["lean", "-j1", "--run", str(HEADERS)], input=count.canonical(queries),
                            capture_output=True, cwd=ROOT, env=env, timeout=120)
    require(result.returncode == 0 and not result.stderr, "header reader " +
            (result.stderr + result.stdout)[:500].decode(errors="replace"))
    records = [parse(line) for line in result.stdout.splitlines()]
    require([r["key"] for r in records] == [q["key"] for q in queries], "header order")
    return {r["key"]: r["imports"] for r in records}


def select(key, edge, emitted):
    status, names = edge["status"], edge["paths"]
    site = key, edge["line"]
    module = edge["name"]
    if status == "external":
        return None
    if module == "ConditionsLoop":
        require(names == [ERASE] and site in PARENTS, "unreviewed erase consumer")
        return PARENTS[site]
    if status == "resolved":
        require(len(names) == 1, "nonunique source")
        return names[0]
    if status == "ambiguous":
        require(CHOICES.get(site) == module and VIEW + module + ".lean" in names,
                "unreviewed choice")
        return VIEW + module + ".lean"
    require(status == "missing", "unsupported header")
    if module == "Program":
        require(physical(key) == ERASE and edge["line"] == 2, "unknown Program consumer")
        role = "comparison" if key == COMPARISON else "propagation"
        target = role + "/Program.lean"
        require(target in emitted, "unavailable erase translation")
    else:
        matches = [p for p in emitted if Path(p).stem == module]
        require(len(matches) == 1, "unresolved " + module)
        target = matches[0]
    return INPUT + target


def reconcile(files, parsed, generated, emitted):
    graph = {p: set() for p in [*files, COMPARISON]}
    seen, uses, records = set(), set(), {}
    require(set(parsed) == {k for k in graph if physical(k).endswith(".lean")}, "header coverage")
    for key, found in parsed.items():
        records[key] = []
        for lex, lean in zip(files[physical(key)]["imports"], found, strict=True):
            target = select(key, lex, emitted)
            path = physical(target)
            expected = None
            if target:
                require(target in graph, "unlisted target")
                graph[key].add(target)
                expected = ROOT / path
                if path.startswith(INPUT):
                    uses.add(path[len(INPUT):])
                    expected = generated / path[len(INPUT):]
            require(lean == dict(line=lex["line"], name=lex["name"],
                                 path=str(expected) if expected else None,
                                 all=False, meta=False, exported=True),
                    f"source resolution mismatch {key}:{lex['line']} {lex['name']} -> {target}")
            seen.add((key, lex["line"]))
            records[key].append(dict(line=lex["line"], name=lex["name"], target=target))
    require(uses == set(emitted), "unused translation")
    require(CHOICES.keys() | PARENTS.keys() <= seen, "missing site")
    return graph, records
